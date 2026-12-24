import SqrtLower.K.G3

/-!
# Node K: facts (G1) and (G3) on good faces

(G1) is `g1` (`SqrtLower/K/G1.lean`, `c_D = 4`); (G3) is `NodeGAux.g3`
(`SqrtLower/K/G3.lean`, `c_K = 10800`), via the area lower bound (G2) `NodeGAux.area_good`
(`SqrtLower/K/G2.lean`) and the tiling of Node G.
-/

namespace SphericalLogEnergy.Strain.SqrtLower

/-- **Node K.** -/
theorem nodeK : NodeK :=
  ⟨4, 10800, by norm_num, by norm_num, fun N Z hZ hρ => ⟨g1 N Z hZ hρ, NodeGAux.g3 N Z hZ hρ⟩⟩

end SphericalLogEnergy.Strain.SqrtLower
