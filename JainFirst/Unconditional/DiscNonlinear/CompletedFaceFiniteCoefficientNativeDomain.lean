module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceFiniteCoefficientWindow

/-! An explicit true-domain certificate for any checked face coefficient
window, preserving its original coefficient functions. -/

@[expose] public noncomputable section

open Function Metric Set
open scoped ContDiff

namespace JainFirst.Unconditional.DiscNonlinear

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {B E : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Refine the metadata of an existing checked window, preserving its
literal principal and zeroth functions, while retaining an explicit
subset witness into the same row's true finite coefficient domain. -/
theorem ActualFiniteFaceCoefficientWindow.refine_native_domain
    {r : ℝ} {G : B × E → E →L[ℝ] E} {Z : B × E → E}
    (R : ActualFiniteFaceCoefficientWindow r G Z)
    {S : Set B} {K Ω : Set (B × E)} (hr : 0 ≤ r)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hS : S ×ˢ closedBall (0:E) r ⊆ K) (hR : S ⊆ R.compactBackground) :
    ∃ N : ActualFiniteFaceCoefficientWindow r G Z,
      S ⊆ N.compactBackground ∧ N.openBackground ×ˢ ball (0:E) r ⊆ Ω := by
  obtain ⟨hCl,U,hU,hCU,hDom⟩ := exists_compact_feature_closure_open_fibre_domain
    hr hK hΩ hKΩ hS
  have hCR : closure S ⊆ R.compactBackground := closure_minimal hR R.compact.isClosed
  let V := R.openBackground ∩ U
  have hCV : closure S ⊆ V := fun x hx ↦ ⟨R.subset_open (hCR hx),hCU hx⟩
  have hVR : V ×ˢ ball (0:E) r ⊆ R.openBackground ×ˢ ball (0:E) r :=
    fun _ hx ↦ ⟨hx.1.1,hx.2⟩
  refine ⟨⟨closure S,V,hCl,R.isOpen.inter hU,hCV,
    R.principal_smooth.mono hVR,R.zeroth_smooth.mono hVR⟩,subset_closure,?_⟩
  exact fun _ hx ↦ hDom ⟨hx.1.2,hx.2⟩

/-- The same standard compact product construction retaining the true
domain alongside smoothness, for a new standalone row. -/
theorem exists_actualFiniteFaceCoefficientWindow_in_native_domain
    {r : ℝ} (hr : 0 ≤ r) {S : Set B} {K Ω : Set (B × E)}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hS : S ×ˢ closedBall (0:E) r ⊆ K)
    (G : B × E → E →L[ℝ] E) (Z : B × E → E)
    (hG : ContDiffOn ℝ ∞ G Ω) (hZ : ContDiffOn ℝ ∞ Z Ω) :
    ∃ R : ActualFiniteFaceCoefficientWindow r G Z,
      S ⊆ R.compactBackground ∧ R.openBackground ×ˢ ball (0:E) r ⊆ Ω := by
  obtain ⟨hCl,U,hU,hCU,hDom⟩ := exists_compact_feature_closure_open_fibre_domain
    hr hK hΩ hKΩ hS
  exact ⟨⟨closure S,U,hCl,hU,hCU,hG.mono hDom,hZ.mono hDom⟩,subset_closure,hDom⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ActualFiniteFaceCoefficientWindow.refine_native_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ActualFiniteFaceCoefficientWindow.refine_native_domain
/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_actualFiniteFaceCoefficientWindow_in_native_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_actualFiniteFaceCoefficientWindow_in_native_domain

end JainFirst.Unconditional.DiscNonlinear
