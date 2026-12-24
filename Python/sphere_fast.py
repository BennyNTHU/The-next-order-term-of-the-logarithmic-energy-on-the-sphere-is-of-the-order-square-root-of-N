"""Step 3, tools: fast summation for V(X) = sum_{i<j} -log|x_i - x_j| on the sphere on the GPU.  Numerical, not a proof.

Splitting by the heat kernel (u = |x - y|^2, t = 1 - u/2, kappa = 1/2 - log 2):
   -log|x-y| = kappa + F(t) + bump(u) - s/2,   F(t) = sum_{1<=l<=L} (2l+1)/(2l(l+1)) exp(-l(l+1)s) P_l(t),
bump(u) := -(1/2)log u - kappa + s/2 - F(t) is negligible for u > rc^2.  With E := L^2 s = rc^2/(4s) the truncation errors are ~exp(-E).
 near field : Verlet list (cell grid, skin), F and F' as Chebyshev series in u;
 far field  : F = sum_lm conj(Y_lm) Y_lm * 2 pi/(l(l+1)) exp(-l(l+1)s); the sums over points by a 2D NUFFT in (theta, phi) (exp-semicircle kernel,
              upsampling 2), the projection to l <= L by one symmetric matrix per m and parity (Legendre functions as trigonometric polynomials).
V - A_N is assembled without the N^2 cancellation (l = 0 and self terms are explicit).
Classes: Fast(N, prec, E, rc)  .grad(X) (Euclidean w_i = sum_j (x_i-x_j)/|x_i-x_j|^2, tangential part), .delta(X) = V - A_N.
Usage:  sphere_fast.py check [N] | time N        (check: against the direct sums of sphere_direct.py)
"""
import math, sys, time
import numpy as np
import cupy as cp
from sphere_direct import KAPPA, C_BHS

SRC = r"""
#define T TYPE
__device__ inline void ker(T x0, int w, T beta, T* v, T* dv, int deriv){   // x0 = offset of the first node (in grid units), nodes x0 + j
  const T hw = (T)0.5*w; for(int j=0;j<w;j++){ T z=(x0+j)/hw; T q=(T)1-z*z; if(q<(T)1e-5){ v[j]=exp(-beta); if(deriv) dv[j]=0; continue; } T r=sqrt(q); T e=exp(beta*(r-(T)1)); v[j]=e; if(deriv) dv[j]=-e*beta*z/r/hw; } }
extern "C" __global__ void spread(const int N,const T* __restrict__ th,const T* __restrict__ ph,T* __restrict__ G,const int M,const int w,const T beta){
  int i=blockIdx.x*blockDim.x+threadIdx.x; if(i>=N) return; T a[16],b[16]; T xt=th[i],xp=ph[i];           // grid coordinates in [0,M)
  int it=(int)ceil(xt-(T)0.5*w), ip=(int)ceil(xp-(T)0.5*w); ker(it-xt,w,beta,a,0,0); ker(ip-xp,w,beta,b,0,0);
  for(int j=0;j<w;j++){ int r=(it+j)%M; if(r<0) r+=M; for(int k=0;k<w;k++){ int c=(ip+k)%M; if(c<0) c+=M; atomicAdd(&G[(size_t)r*M+c],a[j]*b[k]); } } }
extern "C" __global__ void interp(const int N,const T* __restrict__ th,const T* __restrict__ ph,const T* __restrict__ G,T* __restrict__ out,const int M,const int w,const T beta){
  int i=blockIdx.x*blockDim.x+threadIdx.x; if(i>=N) return; T a[16],b[16],da[16],db[16]; T xt=th[i],xp=ph[i];
  int it=(int)ceil(xt-(T)0.5*w), ip=(int)ceil(xp-(T)0.5*w); ker(it-xt,w,beta,a,da,1); ker(ip-xp,w,beta,b,db,1); T f=0,ft=0,fp=0;
  for(int j=0;j<w;j++){ int r=(it+j)%M; if(r<0) r+=M; T s=0,sp=0; for(int k=0;k<w;k++){ int c=(ip+k)%M; if(c<0) c+=M; T g=G[(size_t)r*M+c]; s+=g*b[k]; sp+=g*db[k]; } f+=a[j]*s; ft+=da[j]*s; fp+=a[j]*sp; }
  out[3*i]=f; out[3*i+1]=-ft; out[3*i+2]=-fp; }
extern "C" __global__ void neargrad(const int N,const T* __restrict__ X,const int* __restrict__ nb,const int* __restrict__ nn,const int W,T* __restrict__ out,const T rc2,const T* __restrict__ c,const int D){
  int i=blockIdx.x*blockDim.x+threadIdx.x; if(i>=N) return; T xi=X[4*i],yi=X[4*i+1],zi=X[4*i+2],gx=0,gy=0,gz=0; const int m=nn[i];
  for(int k=0;k<m;k++){ int j=nb[(size_t)k*N+i]; T dx=xi-X[4*j],dy=yi-X[4*j+1],dz=zi-X[4*j+2]; T u=dx*dx+dy*dy+dz*dz; if(u>=rc2) continue;
    T s=(T)2*u/rc2-(T)1,b1=0,b2=0; for(int d=D;d>0;d--){ T t=(T)2*s*b1-b2+c[d]; b2=b1; b1=t; } T Fp=s*b1-b2+c[0]; T q=(T)1/u+(T)2*Fp; gx+=q*dx; gy+=q*dy; gz+=q*dz; }
  out[3*i]=gx; out[3*i+1]=gy; out[3*i+2]=gz; }
extern "C" __global__ void nearen(const int N,const T* __restrict__ X,const int* __restrict__ nb,const int* __restrict__ nn,const int W,double* __restrict__ out,const T rc2,const T* __restrict__ c,const int D,const T c0){
  int i=blockIdx.x*blockDim.x+threadIdx.x; if(i>=N) return; T xi=X[4*i],yi=X[4*i+1],zi=X[4*i+2]; double e=0; const int m=nn[i];
  for(int k=0;k<m;k++){ int j=nb[(size_t)k*N+i]; T dx=xi-X[4*j],dy=yi-X[4*j+1],dz=zi-X[4*j+2]; T u=dx*dx+dy*dy+dz*dz; if(u>=rc2) continue;
    T s=(T)2*u/rc2-(T)1,b1=0,b2=0; for(int d=D;d>0;d--){ T t=(T)2*s*b1-b2+c[d]; b2=b1; b1=t; } T F=s*b1-b2+c[0]; e+=(double)((T)-0.5*log(u)+c0-F); }
  out[i]=e; }
extern "C" __global__ void nlist(const int N,const double* __restrict__ X,const int* __restrict__ ord,const int* __restrict__ cs,const int g,const double cell,const double rs2,int* __restrict__ nb,int* __restrict__ nn,const int W){
  int i=blockIdx.x*blockDim.x+threadIdx.x; if(i>=N) return; double x=X[3*i],y=X[3*i+1],z=X[3*i+2]; int a=(int)((x+1.0001)/cell),b=(int)((y+1.0001)/cell),c=(int)((z+1.0001)/cell),n=0;
  for(int p=a-1;p<=a+1;p++) for(int q=b-1;q<=b+1;q++) for(int r=c-1;r<=c+1;r++){ if(p<0||q<0||r<0||p>=g||q>=g||r>=g) continue; int id=(p*g+q)*g+r;
    for(int k=cs[id];k<cs[id+1];k++){ int j=ord[k]; if(j==i) continue; double dx=x-X[3*j],dy=y-X[3*j+1],dz=z-X[3*j+2]; if(dx*dx+dy*dy+dz*dz<rs2){ if(n<W) nb[(size_t)n*N+i]=j; n++; } } }
  nn[i]=n; }
"""


def good_size(n):
    while True:
        m = n
        for p in (2, 3, 5): 
            while m % p == 0: m //= p
        if m == 1 and n % 2 == 0: return n
        n += 1


_HC = {}


def legendre_H(L, s, dtype):
    """H[parity][m] (K x K) with H_{kk'} = sum_l exp(-s l(l+1))/(l(l+1)) b^{lm}_k b^{lm}_k', where Pbar_lm(cos th) = sum_k b_k cos/sin(k th)"""
    key = (L, round(s, 14), str(dtype))
    if key in _HC: return _HC[key]
    nth = L + 1; th = math.pi * (np.arange(nth) + 0.5) / nth; ct, st = np.cos(th), np.sin(th); ms = np.arange(L + 1); PP = np.zeros((L + 1, L + 1, nth))
    for m in range(L + 1): PP[m, m] = (1 / math.sqrt(2)) if m == 0 else math.sqrt((2 * m + 1) / (2 * m)) * st * PP[m - 1, m - 1]
    for l in range(1, L + 1):
        m = ms[:l]; a = np.sqrt((4 * l * l - 1) / (l * l - m * m)); b = np.sqrt(((l - 1) ** 2 - m * m) / (4 * (l - 1) ** 2 - 1.0)) if l > 1 else np.zeros(1)
        PP[l, :l] = a[:, None] * (ct * PP[l - 1, :l] - (b[:, None] * PP[l - 2, :l] if l > 1 else 0))
    K = L // 2 + 1; H = cp.zeros((2, L + 1, K, K), dtype); l = np.arange(L + 1); gl = np.where(l > 0, np.exp(-s * l * (l + 1.0)) / np.maximum(l * (l + 1.0), 1), 0); thg = cp.asarray(th)
    for par in (0, 1):
        k = cp.arange(K) * 2 + par; valid = k <= L; Cc = cp.cos(k[:, None] * thg) * (2.0 / nth); Cc[k == 0] *= 0.5; Cs = cp.sin(k[:, None] * thg) * (2.0 / nth); Cs[k == nth] *= 0.5
        ls = l[(l % 2 == par)]
        for m in range(L + 1):
            use = ls[ls >= max(m, 1)]
            if len(use) == 0: continue
            B = (Cs if m % 2 else Cc) @ cp.asarray(PP[use, m]).T; B[~valid] = 0; H[par, m] = ((B * cp.asarray(gl[use])) @ B.T).astype(dtype)
    _HC.clear(); _HC[key] = H; return H


class Fast:
    def __init__(self, N, prec=64, E=None, nb=None, w=None, skin=None, verbose=False):
        self.N, self.prec = N, prec; self.T = cp.float64 if prec == 64 else cp.float32
        E = E or (21.0 if prec == 64 else 11.5); w = w or (13 if prec == 64 else 6); nb = nb or (320 if prec == 64 else 130)
        rc = 2 * math.sqrt(nb / N); L = int(math.ceil(2 * E / rc)); Lmax = 900
        if L > Lmax: L = Lmax; rc = 2 * E / L
        self.rc, self.L, self.E, self.w = rc, L, E, w; self.s = rc * rc / (4 * E); self.skin = skin or (0.35 if prec == 64 else 1.1) * 3.81 / math.sqrt(N); self.beta = 2.30 * w
        self.M = good_size(4 * L + 2); self._cheb(); self.H = legendre_H(L, self.s, self.T); self._deconv()
        mod = cp.RawModule(code=SRC.replace("TYPE", "double" if prec == 64 else "float"), options=("--use_fast_math",)); self.k = {n: mod.get_function(n) for n in ("spread", "interp", "neargrad", "nearen", "nlist")}
        self.Xl = None; self.nrebuild = 0
        if verbose: print(f"Fast N={N} FP{prec}: rc {rc:.4f} (nbrs {N*rc*rc/4:.0f}) L {L} grid {self.M} w {w} s {self.s:.3e}", flush=True)

    def _cheb(self):
        D = 44 if self.prec == 64 else 22; n = D + 1; x = np.cos(math.pi * (np.arange(n) + 0.5) / n); u = (x + 1) / 2 * self.rc ** 2; L, s = self.L, self.s
        t = 1 - np.concatenate([u, [0.0]]) / 2; p0, p1 = np.ones_like(t), t.copy(); q0, q1 = np.zeros_like(t), np.ones_like(t); F = np.zeros_like(t); dF = np.zeros_like(t)
        for l in range(1, L + 1):
            c = (2 * l + 1) / (2 * l * (l + 1)) * math.exp(-s * l * (l + 1)); F += c * p1; dF += c * q1
            p0, p1, q0, q1 = p1, ((2 * l + 1) * t * p1 - l * p0) / (l + 1), q1, ((2 * l + 1) * (p1 + t * q1) - l * q0) / (l + 1)
        self.F0 = F[-1]; C = np.cos(np.outer(np.arange(n), math.pi * (np.arange(n) + 0.5) / n)) * 2 / n; C[0] /= 2; cF = C @ F[:-1]; cd = C @ (-0.5 * dF[:-1])      # d/du = -1/2 d/dt
        self.D = D; self.cF, self.cdF = cp.asarray(cF, self.T), cp.asarray(cd, self.T)

    def _deconv(self):
        w, M, L = self.w, self.M, self.L; x, g = np.polynomial.legendre.leggauss(200); x = x * w / 2; g = g * w / 2; f = np.exp(self.beta * (np.sqrt(np.maximum(1 - (2 * x / w) ** 2, 0)) - 1))
        k = np.arange(L + 1); ph = np.array([(g * f * np.cos(2 * math.pi * kk * x / M)).sum() for kk in k]); self.dc = cp.asarray(1 / ph)

    def lists(self, X):
        if self.Xl is not None:
            if float(cp.max(cp.sum((X - self.Xl) ** 2, 1))) < (self.skin / 2) ** 2: return
        N = self.N; rs = self.rc + self.skin; cell = rs * 1.0001; g = int(2.0002 / cell) + 1; c = ((X + 1.0001) / cell).astype(cp.int32); key = (c[:, 0] * g + c[:, 1]) * g + c[:, 2]; o = cp.argsort(key)
        cs = cp.searchsorted(key[o], cp.arange(g ** 3 + 1)).astype(cp.int32); W = int(N * rs * rs / 4 * 1.25 + 30) if self.Xl is None else self.W
        while True:
            nb = cp.empty((W, N), cp.int32) if self.Xl is None or W != self.W else self.nb; nn = cp.empty(N, cp.int32)
            self.k["nlist"](((N + 255) // 256,), (256,), (N, cp.ascontiguousarray(X), o.astype(cp.int32), cs, np.int32(g), np.float64(cell), np.float64(rs * rs), nb, nn, np.int32(W))); mx = int(nn.max())
            if mx <= W: break
            W = mx + 20; self.Xl = None
        self.nb, self.nn, self.W, self.Xl = nb, nn, W, X.copy(); self.nrebuild += 1

    def far(self, X, want="grad"):
        T, N, M, L = self.T, self.N, self.M, self.L; z = cp.clip(X[:, 2], -1, 1); sth = cp.sqrt(X[:, 0] ** 2 + X[:, 1] ** 2); th = cp.arctan2(sth, z); ph = cp.arctan2(X[:, 1], X[:, 0]) % (2 * math.pi)
        gt = (th * (M / (2 * math.pi))).astype(T); gp = (ph * (M / (2 * math.pi))).astype(T); G = cp.zeros((M, M), T); blk = ((N + 127) // 128,)
        self.k["spread"](blk, (128,), (N, gt, gp, G, np.int32(M), np.int32(self.w), T(self.beta)))
        C = cp.fft.rfft2(G)[:, :L + 1]; dc = self.dc.astype(T); k = cp.arange(L + 1); cp_ = C[k] * dc[:, None] * dc[None, :]; cm = C[(-k) % M] * dc[:, None] * dc[None, :]
        CT = C.dtype; A = cp.empty((L + 1, L + 1), CT); ev = slice(0, None, 2); od = slice(1, None, 2)
        A[:, ev] = (cp_[:, ev] + cm[:, ev]) * 0.5; A[:, od] = (cm[:, od] - cp_[:, od]) * CT.type(-0.5j)       # sum_i cos(k th) e^{-im ph},  sum_i sin(k th) e^{-im ph}
        K = L // 2 + 1; Dm = cp.zeros_like(A)
        for par in (0, 1):
            a = cp.zeros((L + 1, K), CT); sub = A[par::2].T; a[:, :sub.shape[1]] = sub; ar = cp.stack([a.real, a.imag], -1); r = cp.matmul(self.H[par], ar); Dm[par::2] = (r[..., 0] + 1j * r[..., 1])[:, :sub.shape[1]].T
        wm = cp.full(L + 1, 2.0, T); wm[0] = 1.0
        S = float(cp.sum((A.conj() * Dm).real.astype(cp.float64) * wm[None, :]))
        if want == "energy": return S
        # Phi(x) = sum_{m>=0} w_m Re[ e^{im ph} sum_k D cos/sin(k th) ]  through the same kernel (grid values, inverse FFT)
        Z = cp.zeros((M, M // 2 + 1), CT); Q = Dm * dc[:, None] * dc[None, :]; Qe = Q[:, ev] * 0.5; Qo = Q[:, od] * CT.type(-0.5j)
        Z[k[:, None], cp.arange(0, L + 1, 2)[None]] += Qe; Z[((-k) % M)[1:, None], cp.arange(0, L + 1, 2)[None]] += Qe[1:]; Z[0, 0:L + 1:2] += Qe[0]
        Z[k[:, None], cp.arange(1, L + 1, 2)[None]] += Qo; Z[((-k) % M)[1:, None], cp.arange(1, L + 1, 2)[None]] -= Qo[1:]; Z[0, 1:L + 1:2] = 0
        g = cp.ascontiguousarray(cp.fft.irfft2(Z, s=(M, M)).astype(T)) * T(M * M); out = cp.empty(3 * N, T); self.k["interp"](blk, (128,), (N, gt, gp, g, out, np.int32(M), np.int32(self.w), T(self.beta)))
        out = out.reshape(N, 3).astype(cp.float64); f = M / (2 * math.pi); ft, fp = out[:, 1] * f, out[:, 2] * f; si = cp.maximum(sth, 1e-300); cphi, sphi = X[:, 0] / si, X[:, 1] / si
        gr = cp.stack([ft * z * cphi - fp / si * sphi, ft * z * sphi + fp / si * cphi, -ft * sth], 1); return S, out[:, 0], gr                # grad of sum_j F(x_i, x_j)

    def _x4(self, X): a = cp.zeros((self.N, 4), self.T); a[:, :3] = X; return a

    def grad(self, X):
        """tangential gradient of V"""
        self.lists(X); o = cp.empty((self.N, 3), self.T); self.k["neargrad"](((self.N + 255) // 256,), (256,), (self.N, self._x4(X), self.nb, self.nn, np.int32(self.W), o, self.T(self.rc ** 2), self.cdF, np.int32(self.D)))
        g = -o.astype(cp.float64) + self.far(X)[2]; return g - cp.sum(g * X, 1, keepdims=True) * X

    def delta(self, X):
        """V - A_N"""
        N = self.N; self.lists(X); R = cp.empty(N, cp.float64); self.k["nearen"](((N + 255) // 256,), (256,), (N, self._x4(X), self.nb, self.nn, np.int32(self.W), R, self.T(self.rc ** 2), self.cF, np.int32(self.D), self.T(-KAPPA + self.s / 2)))
        nearsum = 0.5 * math.fsum(cp.asnumpy(R).tolist()); S = self.far(X, "energy")
        return math.fsum([nearsum, 0.5 * S, -0.5 * N * self.F0, -KAPPA * N / 2, -self.s * N * (N - 1) / 4, 0.25 * N * math.log(N), -0.5 * C_BHS * N])


def check(N=20000):
    import sphere_direct as R
    X = R.fibonacci(N) + 0.2 / math.sqrt(N) * np.random.default_rng(0).standard_normal((N, 3)); X = cp.asarray(X); X /= cp.linalg.norm(X, axis=1, keepdims=True); g0 = R.tangent_grad(X, 64); d0 = R.energy(X) - R.A_N(N)
    for prec in (64, 32):
        F = Fast(N, prec); g = F.grad(X); print(f"  N {N} FP{prec}: V - A_N direct {d0:.6f}, fast {F.delta(X):.6f}; largest error of the gradient relative to sqrt N {float(cp.linalg.norm(g - g0, axis=1).max())/math.sqrt(N):.1e}"); del F


def timing(N):
    from sphere_direct import fibonacci
    X = cp.asarray(fibonacci(N))
    for prec in (64, 32):
        F = Fast(N, prec, verbose=True); F.grad(X); cp.cuda.Device().synchronize(); t = time.time()
        for _ in range(20): F.grad(X)
        cp.cuda.Device().synchronize(); print(f"  FP{prec}: {(time.time()-t)/20*1e3:.1f} ms per gradient"); t = time.time(); F.far(X); cp.cuda.Device().synchronize(); print(f"     far part {1e3*(time.time()-t):.1f} ms"); del F


if __name__ == "__main__":
    if sys.argv[1] == "check": check(*map(int, sys.argv[2:3]))
    else: timing(int(sys.argv[2]))
