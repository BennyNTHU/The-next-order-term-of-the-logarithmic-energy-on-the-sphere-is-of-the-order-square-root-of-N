import SqrtLower.G.CardT

/-!
# Node G: Girard's formula and the tiling

For a hull configuration every face region is measurable
with area its spherical excess (`NodeGAux.area_regionP`, via Girard's formula
`NodeGAux.girard`), and the face regions tile `S²` (`NodeGAux.tiling`).
-/

namespace SphericalLogEnergy.Strain.SqrtLower

theorem nodeG : NodeG := fun _ _ hZ =>
  ⟨fun _ ht => ⟨NodeGAux.measurableSet_regionP hZ ht, NodeGAux.area_regionP hZ ht⟩,
    fun g hg => NodeGAux.tiling hZ g hg⟩

end SphericalLogEnergy.Strain.SqrtLower
