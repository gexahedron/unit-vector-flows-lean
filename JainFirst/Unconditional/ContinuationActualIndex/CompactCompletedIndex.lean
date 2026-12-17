module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeIndex
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompletedFredholm
public import JainFirst.Floer.StripParameterTopology

/-! The limiting principal is recovered by continuity in the compactified strip.
The index reduction is for the literal completed derivative at the retained weight. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Endo" => E →L[ℝ] E
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

open JainFirst.Unconditional.ContinuationActualIndex
open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open Native.Slice.Block

local notation "Square" => ChordInterval × ChordInterval
local notation "face" d:max => (ite (d = true) chordFinish chordStart)

namespace ContinuationSectionCoefficients

variable {S : SpatialStripTube I (M := M) δ planes}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
  {a₀ : HilbertParameters}
  {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := E) 4}
  {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4}

theorem completed_index_of_full_attachments
    (C : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)
    (hδ : 0 ≤ δ) {r : ℝ} (hr : 0 < r)
    (σ : SymplecticForm E) (J : C(Square, AlmostComplexStructure E))
    (hComp : ∀ q, σ.Compatible (J q))
    (J₀ : AlmostComplexStructure E) (h₀ : σ.Compatible J₀)
    (hJ : ∀ z ∈ Floer.closedStrip, C.statePrincipal z =
      (J (stripParameter z.1,chordParameter z.2)).toLinearMap.toContinuousLinearMap)
    (hLag : ∀ b s, σ.IsLagrangian (planes b s))
    (β : Bool → ℝ → Z) (hβ : ∀ p, ContDiffOn ℝ ∞ (β p) Width)
    (hTail : ∀ p, ∃ B ≥ 0, ∀ᶠ s in tail p, ∀ t ∈ Width, ‖C.background (s,t) - β p t‖ ≤ B * Real.exp (-r * |s|))
    (Proj : Bool → ℝ → Endo) (ProjEnd : Bool → Bool → Endo)
    (hProj : ∀ b, ContDiff ℝ ∞ (Proj b)) (hP : ∀ b s, (Proj b s).range = planes b s)
    (hPi : ∀ b s v, Proj b s (Proj b s v) = Proj b s v)
    (hQi : ∀ p b v, ProjEnd p b (ProjEnd p b v) = ProjEnd p b v)
    (hRate : ∀ p b, ∃ A > (0 : ℝ), ∀ᶠ s in tail p,
      ‖Proj b s - ProjEnd p b‖ + ‖deriv (Proj b) s‖ ≤ A * Real.exp (-r * |s|))
    (hEnd : ∀ p,
      NormalizedEndAttachment δ (ProjEnd p false).range (ProjEnd p true).range
        (fun t ↦ C.principal (a₀, β p t, 0))
        (fun t ↦ fderiv ℝ (fun x : E ↦ C.zeroth (a₀, β p t, x)) 0))
    (hQLag : ∀ d b, σ.IsLagrangian (ProjEnd d b).range)
    (hσ : ∀ d t, t ∈ Width → ∀ v w, σ (based (hEnd d) t v) (based (hEnd d) t w) = σ v w) :
    let g (d : Bool) := based (hEnd d)
    let P' := traces g planes
    let Q' := ends g (fun d b ↦ (ProjEnd d b).range)
    let L' := stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap 0 P' 4
    L.IsFredholm ∧ L'.IsFredholm ∧
      L.index = L'.index ∧
      (∀ b s, σ.IsLagrangian (P' b s)) ∧ (∀ d b, σ.IsLagrangian (Q' d b)) ∧
      (∀ d, Disjoint (Q' d false) (Q' d true)) ∧
      ∃ (Y : Bool → ℝ → Endo) (YEnd : Bool → Bool → Endo),
        (∀ b s, (Y b s).range = P' b s) ∧ (∀ d b, (YEnd d b).range = Q' d b) ∧
        (∀ b s x, Y b s (Y b s x) = Y b s x) ∧
        (∀ d b x, YEnd d b (YEnd d b x) = YEnd d b x) ∧
        (∀ b, ContDiff ℝ ∞ (Y b)) ∧
        ∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
          ‖Y b s - YEnd d b‖ + ‖deriv (Y b) s‖ ≤ C * Real.exp (-r * |s|) := by
  let Jp (d : Bool) (t : ℝ) := C.principal (a₀, β d t, (0 : E))
  let Zp (d : Bool) (t : ℝ) := fderiv ℝ (fun x : E ↦ C.zeroth (a₀, β d t, x)) 0
  have he (d : Bool) : ContDiffOn ℝ ∞ (Jp d) Width ∧
      (∃ B ≥ 0, ∀ᶠ s in tail d, ∀ t ∈ Width,
        ‖C.statePrincipal (s,t) - Jp d t‖ + ‖C.statePotential (s,t) - Zp d t‖ ≤ B * Real.exp (-r * |s|)) := by
    obtain ⟨B,hB,hT⟩ := hTail d
    have h := C.exactTimeReference d (β d) (hβ d)
      (cobordismFixedBoundary_exponentialMatrixRate_tendsto hr d) hB hT
    exact ⟨h.1,h.2.2.1⟩
  have hFace (d : Bool) (t : ℝ) (ht : t ∈ Width) (v : E) :
      Jp d t v = J (face d,chordParameter t) v := by
    obtain ⟨B,_,hB⟩ := (he d).2
    have hBr := (cobordismFixedBoundary_exponentialMatrixRate_tendsto hr d).const_mul B
    rw [mul_zero] at hBr
    have ha : Tendsto (fun s : ℝ ↦ C.statePrincipal (s,t)) (tail d) (𝓝 (Jp d t)) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hB.mono fun s h ↦ le_trans (le_add_of_nonneg_right (norm_nonneg
          (C.statePotential (s,t) - Zp d t))) (h t ht)) hBr)
    have hc : Continuous (fun q ↦ (J q).toLinearMap.toContinuousLinearMap) :=
      AlmostComplexStructure.continuous_iff.mp J.continuous
    have hd : Tendsto stripParameter (tail d) (𝓝 (face d)) := by
      cases d
      · exact stripParameter_tendsto_atBot
      exact stripParameter_tendsto_atTop
    have hb : Tendsto (fun s : ℝ ↦ (J (stripParameter s,chordParameter t)).toLinearMap.toContinuousLinearMap)
        (tail d) (𝓝 (J (face d,chordParameter t)).toLinearMap.toContinuousLinearMap) :=
      hc.continuousAt.tendsto.comp (hd.prodMk_nhds tendsto_const_nhds)
    let _ : (tail d).NeBot := by
      cases d
      · change (atBot : Filter ℝ).NeBot
        infer_instance
      · change (atTop : Filter ℝ).NeBot
        infer_instance
    have heq := tendsto_nhds_unique_of_eventuallyEq ha hb (Eventually.of_forall fun s ↦ hJ (s,t) ht)
    exact DFunLike.congr_fun heq v
  obtain ⟨M,hM,hLit⟩ := C.exists_exactStateOperator
  have hJs : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint)) Floer.closedStrip :=
    C.statePrincipal_smooth.congr (fun z hz ↦ (hJ z hz).symm)
  have h := index_of_attachments σ J hComp J₀ h₀ planes (fun d b ↦ (ProjEnd d b).range)
    hLag hQLag Proj ProjEnd hProj hP (fun _ _ ↦ rfl) hPi hQi hr hRate hJs C.statePrincipal
    C.statePotential C.statePrincipal_smooth.continuousOn C.statePotential_smooth.continuousOn
    (fun z hz v ↦ DFunLike.congr_fun (hJ z hz) v) Jp Zp (fun d ↦ (he d).1) hFace
    (fun d ↦ (he d).2) M hM hδ hEnd hσ
  rw [hLit] at h
  exact h

end ContinuationSectionCoefficients
end JainFirst.Pairwise.NativeSelectedContinuationFredholm
