module

public import JainFirst.Pairwise.NativeCylindricalAlignedSplitData
public import JainFirst.Pairwise.NativeCylindricalAdmissibleFamily

/-!
# Admissible cylindrical families over arbitrary aligned end paths

The full original height and boundary geometry are retained. The end paths
are supplied by one aligned reference bundle, rather than restricted to the
Cayley seed. The same supported Hilbert-family constructor is applied to
its literal cylindrical datum; no regular parameter is selected here.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalAlignedAdmissible

open Analysis Floer GraphTrace NativeCylindricalAdmissible
open NativeCylindricalOriginalEnds (AlignedEndReferences)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {E : Type} [Fintype E] [DecidableEq E] (edge : E)
  (B : AlignedEndReferences E)

/-- The actual supported family on the literal cylinder of the supplied
aligned paths, retaining the height, stage and full perturbation region. -/
abbrev ActualFamily (s : Finset E) (a : Dart E → Vec3) :=
  Family (NativeCylindricalReindex.RemainingDart edge) W
    (NativeCylindricalAligned.actualSharedData edge B s a
      (R * horizontalTraceRotation.im))

/-- Every aligned bundle has an actual admissible Hilbert family, with
no regularity, inverse, compactness or extra end hypothesis supplied. -/
theorem exists_actualFamily (s : Finset E) (a : Dart E → Vec3) :
    Nonempty (ActualFamily W edge B s a) :=
  exists_family _ W _

end JainFirst.Pairwise.NativeCylindricalAlignedAdmissible
