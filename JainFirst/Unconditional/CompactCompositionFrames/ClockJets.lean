module

public import JainFirst.Unconditional.CompactCompositionFrames.Perturbation
public import JainFirst.Unconditional.ContinuationBreakingFrames.SpliceFrames
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections

/-! A uniform first derivative bound for the coefficient clock, including its compactification at the two ends. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width

open JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.ContinuationBreakingFrames


open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Native.BlockG2 (lengthShift lengthShift_stripParameter continuous_lengthShift)

local notation "S₀" => JainFirst.Floer.closedStrip

def clocks (T : ℝ) (z : Point) : ℝ × ℝ :=
  (coefficientLength T z.1,relativeScale T)

theorem clocks_smooth (T : ℝ) : ContDiff ℝ ∞ (clocks T) := by
  have hc := contDiff_continuationBoundedLength 1
  exact (((hc.comp (contDiff_fst.add contDiff_const)).add (hc.comp contDiff_fst)).add
    (hc.comp (contDiff_fst.sub contDiff_const))).prodMk contDiff_const

theorem clip_differential :
    ∃ B ≥ 0, ∀ s : ℝ, ‖fderiv ℝ (continuationBoundedLength 1) s‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := exists_fderiv_bound_of_compact
    (contDiff_continuationBoundedLength 1) (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
  refine ⟨B,hB,fun s ↦ ?_⟩
  by_cases hl : s < -2
  · have hh : continuationBoundedLength 1 =ᶠ[𝓝 s] (fun _ ↦ (-2 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hl] with x hx
      exact clip_left (mem_Iio.mp hx).le
    rw [hh.fderiv_eq, fderiv_const_apply, norm_zero]
    exact hB
  by_cases hr : 2 < s
  · have hh : continuationBoundedLength 1 =ᶠ[𝓝 s] (fun _ ↦ (2 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with x hx
      exact clip_right (mem_Ioi.mp hx).le
    rw [hh.fderiv_eq, fderiv_const_apply, norm_zero]
    exact hB
  exact h s ⟨le_of_not_gt hl,le_of_not_gt hr⟩

theorem clocks_bound :
    ∃ B ≥ 0, ∀ (T : ℝ) (z : Point), z ∈ S₀ →
      ‖fderivWithin ℝ (clocks T) S₀ z‖ ≤ B := by
  obtain ⟨C,hC0,hC⟩ := clip_differential
  refine ⟨C+C+C,by positivity,fun T z hz ↦ ?_⟩
  let L (a : ℝ) := (fderiv ℝ (continuationBoundedLength 1) (z.1+a)).comp
    (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hd (a : ℝ) : HasFDerivAt (fun w : Point ↦ continuationBoundedLength 1 (w.1+a)) (L a) z :=
    by
      have ht : HasFDerivAt (fun w : Point ↦ w.1 + a) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
        hasFDerivAt_fst.add_const a
      have hc := ((contDiff_continuationBoundedLength 1).differentiable
        (by simp) (z.1+a)).hasFDerivAt.comp z ht
      exact hc
  have hL (a : ℝ) : ‖L a‖ ≤ C :=
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))).trans (hC _)
  have hD : HasFDerivAt (clocks T) ((L T + L 0 + L (-T)).prod (0 : Point →L[ℝ] ℝ)) z := by
    have h := (((hd T).add (hd 0)).add (hd (-T))).prodMk (hasFDerivAt_const (relativeScale T) z)
    simp only [add_zero,← sub_eq_add_neg] at h
    exact h
  rw [hD.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_closedStrip_sections z hz),
    ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero]
  exact max_le ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (hL T) (hL 0))) (hL (-T)))) (by positivity)

theorem stripParameter_dense : DenseRange stripParameter := by
  have hc : IsPreconnected (closure (range stripParameter)) :=
    (isPreconnected_range continuous_stripParameter).closure
  have h₀ : chordStart ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atBot
      (Eventually.of_forall fun s ↦ mem_range_self s)
  have h₁ : chordFinish ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atTop
      (Eventually.of_forall fun s ↦ mem_range_self s)
  intro r
  exact hc.Icc_subset h₀ h₁ ⟨r.property.1, r.property.2⟩

theorem clocks_compactified (T : ℝ) (hT : 0 ≤ T) :
    ∃ ℓ : C(Square, ℝ × ℝ), stripMap ℓ = clocks T ∧
      ∀ q, ℓ q ∈ Icc (-6 : ℝ) 6 ×ˢ Icc (0 : ℝ) 1 := by
  obtain ⟨l,hl,_,_⟩ := exists_continuationBoundedLength_compactification zero_le_one
  let f (a : ℝ) : C(Square, ℝ) := ⟨fun q ↦ l (lengthShift a q.1),
    l.continuous.comp (continuous_lengthShift.comp (continuous_const.prodMk continuous_fst))⟩
  let ℓ := (f T + f 0 + f (-T)).prodMk (ContinuousMap.const Square (relativeScale T))
  have he (s : ℝ) (t : ChordInterval) :
      ℓ (stripParameter s,t) = (coefficientLength T s,relativeScale T) := by
    change (l (lengthShift T (stripParameter s)) + l (lengthShift 0 (stripParameter s)) +
      l (lengthShift (-T) (stripParameter s)),_) = _
    simp only [lengthShift_stripParameter,hl,add_zero,coefficientLength,sub_eq_add_neg]
    rfl
  refine ⟨ℓ,funext (fun z ↦ he z.1 (chordParameter z.2)),fun q ↦ ?_⟩
  let K := Icc (-6 : ℝ) 6 ×ˢ Icc (0 : ℝ) 1
  have hc : IsClosed ((fun r ↦ ℓ (r,q.2)) ⁻¹' K) :=
    (isClosed_Icc.prod isClosed_Icc).preimage (ℓ.continuous.comp (continuous_id.prodMk continuous_const))
  suffices hh : range stripParameter ⊆ (fun r ↦ ℓ (r,q.2)) ⁻¹' K from
    closure_minimal hh hc (stripParameter_dense q.1)
  rintro _ ⟨s,rfl⟩
  change ℓ (stripParameter s,q.2) ∈ K
  rw [he]
  exact ⟨coefficientLength_range T s,relativeScale_nonneg _,relativeScale_le_one hT⟩

end JainFirst.Unconditional.CompactCompositionFrames
