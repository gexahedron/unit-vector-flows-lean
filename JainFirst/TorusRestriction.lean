module

public import JainFirst.LocalizedMirrorFunctor

/-! # The full subcategory on the critical torus -/

@[expose] public noncomputable section
namespace JainFirst
open TauCeti
variable {k O : Type} [Field k] [CharP k 2]
  {Q : ParityLinearQuiver.{0, 0, 0} k O} (C : AInfinityCategory Q) (T : O)

/-- All arities are pulled back along the inclusion of the torus object. -/
abbrev torusRestriction := C.toCurvedAInfinityCategory.pullbackFlat (fun _ : Unit => T)
  (fun _ => C.curvature_zero T)

end JainFirst
