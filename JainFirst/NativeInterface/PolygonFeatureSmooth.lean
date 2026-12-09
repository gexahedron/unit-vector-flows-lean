module

public import JainFirst.NativeInterface.PolygonFeatureFirstJet

/-! The retained value and two original directional feature jets are smooth
on the actual punctured closed source. -/

public noncomputable section

open scoped ContDiff

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (d : Domain n) (S : SobolevData)
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Smooth physical features give a smooth cylindrical first jet, including
both derivative directions on each nonpunctured side. -/
theorem contDiffOn_polygonFeatureFirstJet (hS : S.Valid d) {f : ℂ → Z}
    (hf : ContDiffOn ℝ ∞ f d.surface) :
    ContDiffOn ℝ ∞ (polygonFeatureFirstJet d S f) d.surface := by
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ f d.surface) d.surface :=
    hf.fderivWithin d.uniqueDiffOn_surface (by simp)
  exact hf.prodMk ((hD.clm_apply hS.1).prodMk (hD.clm_apply hS.2.1))

end JainFirst.NativeInterface
