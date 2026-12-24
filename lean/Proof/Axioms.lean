import Proof.Main

/-!
Prints the axioms of Theorem 1 and of its main ingredients. Not part of the default target; run
`lake env lean Proof/Axioms.lean` after `lake build`.
-/

#check (Paper3.theorem_1 : Paper3.Theorem_1)
#print axioms Paper3.theorem_1
#print axioms Paper3.twoSidedBounds
#print axioms Paper3.lowerTarget
#print axioms Paper3.upperTarget
#print axioms SphericalLogEnergy.QuadGain.perBoxGain_40
