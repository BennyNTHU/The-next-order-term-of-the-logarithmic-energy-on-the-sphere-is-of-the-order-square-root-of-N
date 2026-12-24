/-
Node C (the cell lemma).

The cell construction and its energy (`C/Cell*.lean`: Piola transform of the planar field
through the area-preserving chart, chordal/ellipse squeeze, strain-gradient error) reduce
`NodeC` to the planar expansion `PlanarEnergyBound` (`C/Ray*.lean`, `C/Energy*.lean`:
second-order expansion in the strain on each ray, six-fold averaging of the linear term).
-/
import SqrtUpper.C.Cell
import SqrtUpper.C.Energy4

namespace Paper3.SqrtUpper

theorem nodeC : NodeC := C.nodeC_of_planar C.planarEnergyBound

end Paper3.SqrtUpper
