"""Step 3, tools: direct O(N^2) sums for the energy of N points on the sphere on the GPU, starting configurations, defects."""
import math
import numpy as np
import cupy as cp

KAPPA = 0.5 - math.log(2.0)
C_BHS = 2 * math.log(2) + 0.5 * math.log(2 / 3) + 3 * math.log(math.sqrt(math.pi) / math.gamma(1 / 3))
TILE = 256


def A_N(N):
    return KAPPA * N * N / 2 - 0.25 * N * math.log(N) + 0.5 * C_BHS * N


_SRC = r"""
extern "C" __global__ void grad_T(const T* __restrict__ X, T* __restrict__ W, const int N) {
    __shared__ T sx[TILE], sy[TILE], sz[TILE];
    const int i = blockIdx.x * blockDim.x + threadIdx.x;
    T xi = 0, yi = 0, zi = 0;
    if (i < N) { xi = X[3*i]; yi = X[3*i+1]; zi = X[3*i+2]; }
    T wx = 0, wy = 0, wz = 0;
    for (int base = 0; base < N; base += TILE) {
        const int j = base + threadIdx.x;
        if (j < N) { sx[threadIdx.x] = X[3*j]; sy[threadIdx.x] = X[3*j+1]; sz[threadIdx.x] = X[3*j+2]; }
        else { sx[threadIdx.x] = 1e3; sy[threadIdx.x] = 1e3; sz[threadIdx.x] = 1e3; }
        __syncthreads();
        #pragma unroll 8
        for (int k = 0; k < TILE; k++) {
            const T dx = xi - sx[k], dy = yi - sy[k], dz = zi - sz[k];
            const T d2 = dx*dx + dy*dy + dz*dz;
            const T r = (base + k == i || base + k >= N) ? (T)0 : (T)1 / d2;
            wx += dx * r; wy += dy * r; wz += dz * r;
        }
        __syncthreads();
    }
    if (i < N) { W[3*i] = wx; W[3*i+1] = wy; W[3*i+2] = wz; }
}
extern "C" __global__ void energy_rows(const double* __restrict__ X, double* __restrict__ R, const int N) {
    __shared__ double sx[TILE], sy[TILE], sz[TILE];
    const int i = blockIdx.x * blockDim.x + threadIdx.x;
    double xi = 0, yi = 0, zi = 0;
    if (i < N) { xi = X[3*i]; yi = X[3*i+1]; zi = X[3*i+2]; }
    double s = 0, c = 0;   // Kahan
    for (int base = 0; base < N; base += TILE) {
        const int j = base + threadIdx.x;
        if (j < N) { sx[threadIdx.x] = X[3*j]; sy[threadIdx.x] = X[3*j+1]; sz[threadIdx.x] = X[3*j+2]; }
        __syncthreads();
        for (int k = 0; k < TILE; k++) {
            if (base + k > i && base + k < N) {   // j > i: each unordered pair once
                const double dx = xi - sx[k], dy = yi - sy[k], dz = zi - sz[k];
                const double t = -0.5 * log(dx*dx + dy*dy + dz*dz) - c;
                const double u = s + t; c = (u - s) - t; s = u;
            }
        }
        __syncthreads();
    }
    if (i < N) R[i] = s;
}
"""


def _kernels():
    f = cp.RawModule(code=_SRC.replace("grad_T", "grad_f").replace("energy_rows", "energy_rows_unused")
                     .replace("T*", "float*").replace("(T)", "(float)").replace("T ", "float ")
                     .replace("TILE", str(TILE)), options=("--use_fast_math",))
    d = cp.RawModule(code=_SRC.replace("grad_T", "grad_d").replace("T*", "double*").replace("(T)", "(double)")
                     .replace("T ", "double ").replace("TILE", str(TILE)))
    return f.get_function("grad_f"), d.get_function("grad_d"), d.get_function("energy_rows")


K32, K64, KE = None, None, None


def _init():
    global K32, K64, KE
    if K32 is None:
        K32, K64, KE = _kernels()


def wsum(X, prec):
    """w_i = sum_j (x_i-x_j)/|x_i-x_j|^2 for X (N,3) float64 cupy array; returns float64."""
    _init()
    N = X.shape[0]
    grid = ((N + TILE - 1) // TILE,)
    if prec == 32:
        Xf = cp.ascontiguousarray(X, dtype=cp.float32)
        W = cp.empty_like(Xf)
        K32(grid, (TILE,), (Xf, W, np.int32(N)))
        return W.astype(cp.float64)
    W = cp.empty_like(X)
    K64(grid, (TILE,), (cp.ascontiguousarray(X), W, np.int32(N)))
    return W


def tangent_grad(X, prec):
    W = wsum(X, prec)
    return -(W - cp.sum(W * X, axis=1, keepdims=True) * X)


def proj(X, V):
    return V - cp.sum(V * X, axis=1, keepdims=True) * X


def energy(X):
    _init()
    N = X.shape[0]
    R = cp.empty(N, dtype=cp.float64)
    KE(((N + TILE - 1) // TILE,), (TILE,), (cp.ascontiguousarray(X), R, np.int32(N)))
    return math.fsum(cp.asnumpy(R).tolist())


def fibonacci(N):
    i = np.arange(N, dtype=np.float64)
    z = 1 - (2 * i + 1) / N
    phi = i * math.pi * (3 - math.sqrt(5))
    r = np.sqrt(1 - z * z)
    return np.stack([r * np.cos(phi), r * np.sin(phi), z], axis=1)


def icosadeltahedral(h):
    """Class-I geodesic grid: each icosahedron face split at frequency h, projected radially; N = 10 h^2 + 2."""
    t = (1 + math.sqrt(5)) / 2
    V = np.array([[-1, t, 0], [1, t, 0], [-1, -t, 0], [1, -t, 0], [0, -1, t], [0, 1, t], [0, -1, -t], [0, 1, -t],
                  [t, 0, -1], [t, 0, 1], [-t, 0, -1], [-t, 0, 1]], dtype=np.float64)
    F = [(0, 11, 5), (0, 5, 1), (0, 1, 7), (0, 7, 10), (0, 10, 11), (1, 5, 9), (5, 11, 4), (11, 10, 2), (10, 7, 6), (7, 1, 8),
         (3, 9, 4), (3, 4, 2), (3, 2, 6), (3, 6, 8), (3, 8, 9), (4, 9, 5), (2, 4, 11), (6, 2, 10), (8, 6, 7), (9, 8, 1)]
    P = []
    for a, b, c in F:
        for i in range(h + 1):
            for j in range(h + 1 - i):
                P.append((V[a] * (h - i - j) + V[b] * i + V[c] * j) / h)
    P = np.array(P); P /= np.linalg.norm(P, axis=1, keepdims=True)
    P = np.unique(np.round(P, 12), axis=0)
    assert len(P) == 10 * h * h + 2, len(P)
    return P / np.linalg.norm(P, axis=1, keepdims=True)


def defects(X):
    from scipy.spatial import ConvexHull
    h = ConvexHull(X)
    N = X.shape[0]
    nb = [set() for _ in range(N)]
    for a, b, c in h.simplices:
        nb[a].update((b, c)); nb[b].update((a, c)); nb[c].update((a, b))
    z = np.array([len(s) for s in nb])
    q = 6 - z
    bad = np.nonzero(q)[0]
    seen, clusters = set(), 0
    for v in bad:
        if v in seen: continue
        clusters += 1
        stack = [v]; seen.add(v)
        while stack:
            u = stack.pop()
            for w in nb[u]:
                if q[w] != 0 and w not in seen:
                    seen.add(w); stack.append(w)
    return {"n5": int(np.sum(z == 5)), "n7": int(np.sum(z == 7)), "n_other": int(np.sum((z != 5) & (z != 6) & (z != 7))),
            "sum_abs_q": int(np.sum(np.abs(q))), "Q_ex": int(np.sum(np.abs(q)) - 12), "clusters": clusters,
            "charge": int(np.sum(q))}
