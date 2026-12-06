module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Isomorphisms
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesAmbient
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets

/-! Compactly supported smooth interior states separate the two exact
covectors on the moving original trace domain, not an ambient enlargement. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer NativeInterface.V2 Native.StripAnalysis
  JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

namespace InteriorPhaseTest

/-- The actual weighted source covector. It restricts the raw reader to
the literal (neck-dependent) nonlinear splice trace planes. -/
def sourceFunctional (K : InteriorPhaseTest E) (hδ : 0 ≤ δ)
    (a : ℝ) (e : E ≃L[ℝ] E) :
    StripW1p δ planes 4 →L[ℝ] ℝ :=
  (K.ambientFunctional δ hδ a e).comp (StripW1p δ planes 4).subtypeL

theorem cutoff_ne_zero_of_normalized (K : InteriorPhaseTest E) {f : Point → E}
    (h : (∫ z, K.cutoff z * K.covector (f z)) = 1) : K.cutoff ≠ 0 := by
  intro h₀
  simp [h₀] at h

theorem covector_ne_zero_of_normalized (K : InteriorPhaseTest E) {f : Point → E}
    (h : (∫ z, K.cutoff z * K.covector (f z)) = 1) : K.covector ≠ 0 := by
  intro h₀
  simp [h₀] at h

/-- One compactly supported displacement reads nontrivially on its own
phase and exactly zero on the opposite phase. Its trace is zero at both
actual boundary curves. -/
private theorem exists_separating_source_state
    (K J : InteriorPhaseTest E) (hδ : 0 ≤ δ) (a b : ℝ) (e f : E ≃L[ℝ] E)
    (hK : K.cutoff ≠ 0) (hℓ : K.covector ≠ 0)
    (hSep : ∀ z : Point, J.cutoff (z + (b, 0)) * K.cutoff (z + (a, 0)) = 0) :
    ∃ x : StripW1p δ planes 4,
      0 < K.sourceFunctional hδ a e x ∧ J.sourceFunctional hδ b f x = 0 := by
  have hEval : ∃ v : E, K.covector v ≠ 0 := by
    by_contra! h
    exact hℓ (ContinuousLinearMap.ext h)
  obtain ⟨v₀, hv₀⟩ := hEval
  let v : E := (K.covector v₀)⁻¹ • v₀
  have hv : K.covector v = 1 := by
    simp [v, inv_mul_cancel₀ hv₀]
  let g : Point → ℝ := fun z ↦ K.cutoff (z + (a, 0))
  have hg : ContDiff ℝ ∞ g :=
    K.smooth.comp (contDiff_id.add contDiff_const)
  have hc : HasCompactSupport g :=
    K.compact.comp_homeomorph (Homeomorph.addRight ((a, 0) : Point))
  have hInterior (z : Point) (hz : z ∉ Floer.openStrip) : g z = 0 := by
    change K.cutoff (z + (a, 0)) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    apply hz
    have hh := K.interior hs
    change (z + (a, 0)).2 ∈ Ioo (0 : ℝ) 1 at hh
    change z.2 ∈ Ioo (0 : ℝ) 1
    simpa only [Prod.snd_add, add_zero] using hh
  let ξ : Point → E := fun z ↦ g z • e.symm v
  have hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip := (hg.smul contDiff_const).contDiffOn
  have hξc : HasCompactSupport ξ := hc.smul_right
  have hplanes (s : ℝ) : ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s := by
    have h₀ : (s, (0 : ℝ)) ∉ Floer.openStrip := by change ¬ (0 : ℝ) ∈ Ioo 0 1; simp
    have h₁ : (s, (1 : ℝ)) ∉ Floer.openStrip := by change ¬ (1 : ℝ) ∈ Ioo 0 1; simp
    simp [ξ, hInterior _ h₀, hInterior _ h₁]
  obtain ⟨x, hx, _⟩ := mem_stripW1p_of_hasCompactSupport δ planes hξ hξc hplanes
  refine ⟨x, ?_, ?_⟩
  · change 0 < K.ambientFunctional δ hδ a e x.val
    rw [K.ambientFunctional_apply_smoothJet hδ hx a e]
    have hSame : (fun z ↦ K.cutoff (z + (a, 0)) * K.covector (e (ξ z))) =
        (fun z ↦ g z * g z) := by
      funext z
      simp only [ξ, map_smul, ContinuousLinearEquiv.apply_symm_apply, hv, smul_eq_mul, mul_one]
      rfl
    rw [hSame]
    have hSquare : HasCompactSupport (fun z ↦ g z * g z) := hc.mul_left
    have hNonzero : ∃ z, g z * g z ≠ 0 := by
      by_contra! h
      apply hK
      funext w
      have h₀ := h (w - (a, 0))
      dsimp [g] at h₀
      rw [sub_add_cancel, mul_eq_zero] at h₀
      exact h₀.elim id id
    obtain ⟨z, hz⟩ := hNonzero
    have hPos : 0 < ∫ z, g z * g z ∂(volume : Measure Point) :=
      (hg.continuous.mul hg.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
        hSquare (fun _ ↦ mul_self_nonneg _) hz
    have hI :
        (∫ z in Floer.openStrip, g z * g z ∂(volume : Measure Point)) =
          ∫ z, g z * g z ∂(volume : Measure Point) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz ↦ by simp [hInterior z hz])
    exact lt_of_lt_of_eq hPos hI.symm
  · change J.ambientFunctional δ hδ b f x.val = 0
    rw [J.ambientFunctional_apply_smoothJet hδ hx b f]
    have hZero : (fun z ↦ J.cutoff (z + (b, 0)) * J.covector (f (ξ z))) = 0 := by
      funext z
      simp only [ξ, map_smul, smul_eq_mul]
      rw [← mul_assoc]
      exact mul_eq_zero_of_left (hSep z) _
    rw [hZero]
    exact integral_zero' _ _

/-- Both original phases survive on the actual fixed-weight trace
completion independently, with closed common kernel of exact codimension two. -/
theorem sourceFunctional_independent
    (K J : InteriorPhaseTest E) (hδ : 0 ≤ δ) (a b : ℝ) (e f : E ≃L[ℝ] E)
    {l r : Point → E}
    (hl : (∫ z, K.cutoff z * K.covector (l z)) = 1)
    (hr : (∫ z, J.cutoff z * J.covector (r z)) = 1)
    (hSep : ∀ z : Point, K.cutoff (z + (a, 0)) * J.cutoff (z + (b, 0)) = 0) :
    let l₀ : StripW1p δ planes 4 →L[ℝ] ℝ := K.sourceFunctional hδ a e
    let r₀ : StripW1p δ planes 4 →L[ℝ] ℝ := J.sourceFunctional hδ b f
    LinearIndependent ℝ ![l₀, r₀] ∧ IsClosed (l₀.ker ⊓ r₀.ker : Set (StripW1p δ planes 4)) ∧
      Module.finrank ℝ (StripW1p δ planes 4 ⧸ (l₀.ker ⊓ r₀.ker)) = 2 := by
  dsimp only
  let l₀ : StripW1p δ planes 4 →L[ℝ] ℝ := K.sourceFunctional hδ a e
  let r₀ : StripW1p δ planes 4 →L[ℝ] ℝ := J.sourceFunctional hδ b f
  obtain ⟨x, hx₁, hx₂⟩ := K.exists_separating_source_state J hδ a b e f
    (K.cutoff_ne_zero_of_normalized hl) (K.covector_ne_zero_of_normalized hl)
    (fun z ↦ (mul_comm _ _).trans (hSep z))
  obtain ⟨y, hy₂, hy₁⟩ := J.exists_separating_source_state K hδ b a f e
    (J.cutoff_ne_zero_of_normalized hr) (J.covector_ne_zero_of_normalized hr) hSep
  change 0 < l₀ x at hx₁
  change r₀ x = 0 at hx₂
  change 0 < r₀ y at hy₂
  change l₀ y = 0 at hy₁
  have hIndepCond : r₀ ≠ 0 ∧ ∀ c : ℝ, c • r₀ ≠ l₀ := by
    refine ⟨?_, ?_⟩
    · intro he
      have h := congrArg (fun m : StripW1p δ planes 4 →L[ℝ] ℝ ↦ m y) he
      exact (ne_of_gt hy₂) (by simpa using h)
    · intro c h
      have he := congrArg (fun m : StripW1p δ planes 4 →L[ℝ] ℝ ↦ m x) h
      have he₀ : (0 : ℝ) = l₀ x := by simpa [hx₂] using he
      exact (ne_of_gt hx₁) he₀.symm
  have hIndep : LinearIndependent ℝ ![l₀, r₀] :=
    (linearIndependent_fin2 (K := ℝ) (f := ![l₀, r₀])).2 hIndepCond
  let A := l₀.prod r₀
  have hker : A.ker = l₀.ker ⊓ r₀.ker := by
    ext z
    change (l₀ z, r₀ z) = 0 ↔ l₀ z = 0 ∧ r₀ z = 0
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  have hSurj : Surjective A.toLinearMap := by
    intro t
    refine ⟨(t.1 / l₀ x) • x + (t.2 / r₀ y) • y, ?_⟩
    change (l₀ _, r₀ _) = t
    apply Prod.ext
    · simp [hx₁.ne', hy₁]
    · simp [hy₂.ne', hx₂]
  refine ⟨hIndep, l₀.isClosed_ker.inter r₀.isClosed_ker, ?_⟩
  change Module.finrank ℝ (StripW1p δ planes 4 ⧸ (l₀.ker ⊓ r₀.ker)) = 2
  rw [← hker]
  calc
    _ = Module.finrank ℝ (ℝ × ℝ) := (A.toLinearMap.quotKerEquivOfSurjective hSurj).finrank_eq
    _ = 2 := by simp [Module.finrank_prod]

end InteriorPhaseTest

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
