module

public import JainFirst.Pairwise.TrinePrescribedScalarEnds
public import JainFirst.Pairwise.TrineScalarTailAsymptotics
public import JainFirst.Pairwise.TrineScalarTailReflection
import all JainFirst.Pairwise.TrinePrescribedScalarEnds
import all JainFirst.Pairwise.TrineScalarTailAsymptotics
import all JainFirst.Pairwise.TrineScalarTailReflection
import all JainFirst.Floer.StripDomain
import all Mathlib.Data.Set.Operations

/-!
# Nonlinear decay of the actual prescribed mixed ends

The common positive rate is selected before the end, the incident solution,
and the continuation datum. The only solution inputs are the native equation,
finite geometric energy, traces, and continuous asymptotic map, discharged by
the actual-end adapter. Constants and entry cuts may depend on the solution.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Point" => (ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "T" => Icc (0 : ℝ) 1
set_option quotPrecheck false in
local notation "S" => (univ : Set ℝ) ×ˢ T
local notation "RLine" => scalarStripRealLine

private theorem mixed_closedStrip_eq : Floer.closedStrip = S := by
  ext z
  simp [Floer.closedStrip]

private theorem mixed_prod_eq : Set.prod (univ : Set ℝ) T = S := by
  ext z
  simp [Set.prod]

private theorem scalar_mem_imaginary_of_re_zero {v : ℂ} (hv : v.re = 0) :
    v ∈ Submodule.span ℝ {I} := by
  apply Submodule.mem_span_singleton.mpr
  refine ⟨v.im, ?_⟩
  apply Complex.ext <;> simp [Complex.real_smul, hv]

/-- Every original scalar within-jet decays at the chosen actual end. -/
def ScalarMixedEndAsymptotics (out : Bool) (u : Point → ℂ) (rate : ℝ) : Prop :=
  ∀ k : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ s in (if out then atBot else atTop), ∀ t ∈ T,
    ‖iteratedFDerivWithin ℝ k u Floer.closedStrip (s, t)‖ ≤
      C * Real.exp (-rate * |s|)

private theorem scalarEndData_small {ε : ℝ} {input out : Bool} {a : ℝ}
    {z : Fin 3 → Point → ℂ} (h : TrineScalarEndData ε input out a z) (i : Fin 3) :
    ∀ r > (0 : ℝ), ∀ᶠ s in (if out then atBot else atTop), ∀ t ∈ T,
      ‖z i (s, t)‖ ≤ r := by
  intro r hr
  have hlim := Metric.tendstoUniformlyOn_iff.mp (h.tendsto_zero i) r hr
  filter_upwards [hlim] with s hs t ht
  exact (by simpa only [dist_zero_left] using hs t ht : ‖z i (s, t)‖ < r).le

private theorem scalarEndData_positive {ε : ℝ} {input : Bool} {a : ℝ}
    {z : Fin 3 → Point → ℂ} (h : TrineScalarEndData ε input false a z) (i : Fin 3) :
    ScalarPositiveTailData (trineScalarEndBlockForce ε input i) RLine
      (if i = 0 then RLine else Submodule.span ℝ {I}) (z i) a := by
  refine ⟨?_, ?_, ?_, scalarEndData_small h i, ?_, ?_⟩
  · simpa only [trineEndLengthSet, Bool.false_eq_true, ite_false] using h.smooth i
  · intro s hs
    rw [mem_scalarStripRealLine]
    exact h.lower i s hs
  · intro s hs
    by_cases hi : i = 0
    · rw [ite_eq_left hi, mem_scalarStripRealLine]
      simpa only [ite_eq_left hi] using h.upper i s hs
    · rw [ite_eq_right hi]
      exact scalar_mem_imaginary_of_re_zero (by simpa only [ite_eq_right hi] using h.upper i s hs)
  · intro w hw
    simpa only [mixed_closedStrip_eq] using h.equation i w hw
  · simpa only [mixed_closedStrip_eq, trineEndLengthSet, Bool.false_eq_true, ite_false]
      using h.finiteEnergy i

private theorem scalarEndData_negative_positive {ε : ℝ} {input : Bool} {a : ℝ}
    {z : Fin 3 → Point → ℂ} (h : TrineScalarEndData ε input true a z) (i : Fin 3) :
    ScalarPositiveTailData (trineScalarEndBlockForce ε (!input) i) RLine
      (if i = 0 then RLine else Submodule.span ℝ {I}) (scalarTailReflect (z i)) a := by
  have hsmooth : ContDiffOn ℝ ∞ (z i) (Iic (-a) ×ˢ T) := by
    simpa only [trineEndLengthSet, ite_true] using h.smooth i
  have hmember {w : Point} (hw : w ∈ Ici a ×ˢ T) :
      scalarTailReflectPoint w ∈ trineEndLengthSet true a ×ˢ T :=
    scalarTailReflectPoint_mapsTo a hw
  have hclosed {w : Point} (hw : w ∈ Ici a ×ˢ T) : w ∈ Floer.closedStrip := hw.2
  refine ⟨contDiffOn_scalarTailReflect hsmooth, ?_, ?_,
    scalarTailReflect_uniform_small (scalarEndData_small h i), ?_, ?_⟩
  · intro s hs
    apply scalarTail_star_mem_real
    rw [mem_scalarStripRealLine]
    exact h.lower i (-s) (neg_le_neg hs)
  · intro s hs
    by_cases hi : i = 0
    · rw [ite_eq_left hi]
      apply scalarTail_star_mem_real
      rw [mem_scalarStripRealLine]
      simpa only [ite_eq_left hi, scalarTailReflectPoint] using h.upper i (-s) (neg_le_neg hs)
    · rw [ite_eq_right hi]
      apply scalarTail_star_mem_imaginary
      exact scalar_mem_imaginary_of_re_zero
        (by simpa only [ite_eq_right hi, scalarTailReflectPoint] using h.upper i (-s) (neg_le_neg hs))
  · intro w hw
    have hD := scalarTailReflect_fderivWithin_closedStrip (hclosed hw)
      (h.differentiableWithinStrip i _ (hmember hw))
    rw [← mixed_closedStrip_eq, hD.1, hD.2]
    by_cases hi : i = 0
    · rw [trineScalarEndBlockForce, ite_eq_left hi]
      apply trineScalarEnd_equation_reflect ε input
      simpa only [trineScalarEndBlockForce, ite_eq_left hi] using h.equation i _ (hmember hw)
    · rw [trineScalarEndBlockForce, ite_eq_right hi, add_zero]
      apply scalarNormalEnd_equation_reflect
      simpa only [trineScalarEndBlockForce, ite_eq_right hi, add_zero] using h.equation i _ (hmember hw)
  · have hG : IntegrableOn
        ((fun w ↦ ‖fderivWithin ℝ (z i) Floer.closedStrip w (1, 0)‖ ^ 2) ∘
          scalarTailReflectPoint) (Ici a ×ˢ T) := by
      apply integrableOn_scalarTailReflectPoint
      simpa only [trineEndLengthSet, ite_true] using h.finiteEnergy i
    apply hG.congr_fun ?_ (measurableSet_Ici.prod measurableSet_Icc)
    intro w hw
    have hD := scalarTailReflect_fderivWithin_closedStrip (hclosed hw)
      (h.differentiableWithinStrip i _ (hmember hw))
    change ‖fderivWithin ℝ (z i) Floer.closedStrip (scalarTailReflectPoint w) (1, 0)‖ ^ 2 =
      ‖fderivWithin ℝ (scalarTailReflect (z i)) S w (1, 0)‖ ^ 2
    rw [← mixed_closedStrip_eq, hD.1, norm_neg, norm_star]

/-- One genuine positive nonlinear rate works at all four prescribed chords,
at both ends, and for all three physical complex blocks. -/
theorem exists_trineScalarEnd_uniform_mixedAsymptotics {ε : ℝ}
    (hε : 0 < ε) (hπ : 2 * ε ≤ Real.pi) :
    ∃ γ > (0 : ℝ), ∀ (input out : Bool) (a : ℝ) (z : Fin 3 → Point → ℂ),
      TrineScalarEndData ε input out a z →
      ∀ i : Fin 3, ScalarMixedEndAsymptotics out (z i) γ := by
  obtain ⟨γ, hγ, htan, hnormal⟩ :=
    exists_trineScalarEnd_uniform_positiveTail_asymptotics hε hπ
  have hpos (input : Bool) (a : ℝ) (u : Point → ℂ) (i : Fin 3)
      (h : ScalarPositiveTailData (trineScalarEndBlockForce ε input i) RLine
        (if i = 0 then RLine else Submodule.span ℝ {I}) u a) :
      ScalarPositiveTailAsymptotics u γ := by
    by_cases hi : i = 0
    · apply htan input a u
      simpa only [trineScalarEndBlockForce, ite_eq_left hi] using h
    · apply hnormal a u
      simpa only [trineScalarEndBlockForce, ite_eq_right hi] using h
  refine ⟨γ, hγ, fun input out a z h i k ↦ ?_⟩
  cases out
  · obtain ⟨C, hC, hjet⟩ := hpos input a (z i) i (scalarEndData_positive h i) k
    refine ⟨C, hC, ?_⟩
    filter_upwards [hjet, eventually_ge_atTop (0 : ℝ)] with s hs hnon t ht
    simpa only [mixed_closedStrip_eq, abs_of_nonneg hnon] using hs t ht
  · obtain ⟨C, hC, hjet⟩ := hpos (!input) a (scalarTailReflect (z i)) i
      (scalarEndData_negative_positive h i) k
    refine ⟨C, hC, ?_⟩
    filter_upwards [tendsto_neg_atBot_atTop.eventually hjet,
      eventually_le_atBot (0 : ℝ)] with s hs hnon t ht
    have hnorm := norm_iteratedFDerivWithin_scalarTailReflect_closedStrip
      (z i) (z := (-s, t)) ht k
    have he : scalarTailReflectPoint (-s, t) = (s, t) := by simp [scalarTailReflectPoint]
    rw [he] at hnorm
    have hbound := hs t ht
    rw [← mixed_closedStrip_eq, hnorm] at hbound
    simpa only [abs_of_nonpos hnon, neg_mul_neg] using hbound

private theorem iteratedFDerivWithin_finite_components
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → Fin 3 → ℂ} {U : Set X} {x : X}
    (hf : ContDiffWithinAt ℝ ∞ f U x) (hU : UniqueDiffOn ℝ U) (hx : x ∈ U) (k : ℕ) :
    iteratedFDerivWithin ℝ k f U x = ContinuousMultilinearMap.pi
      (fun i : Fin 3 ↦ iteratedFDerivWithin ℝ k (fun y ↦ f y i) U x) := by
  ext m i
  let P : (Fin 3 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have h := P.iteratedFDerivWithin_comp_left hf hU hx (show (k : ℕ∞ω) ≤ ∞ by simp)
  exact (congrArg (fun L ↦ L m) h).symm

/-- The three physical scalar jet bounds control the complete native fibre
jet through the actual fixed coordinate equivalence. No model jet is substituted. -/
theorem trineEndCoordinate_jet_bound_of_components
    {ξ : Point → TrineArcFibre} {U : Set Point} {w : Point}
    (hξ : ContDiffWithinAt ℝ ∞ ξ U w) (hU : UniqueDiffOn ℝ U) (hw : w ∈ U)
    (k : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hscalar : ∀ i : Fin 3,
      ‖iteratedFDerivWithin ℝ k (fun y ↦ trineArcComplexCoordinates (ξ y) i) U w‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ k ξ U w‖ ≤
      ‖trineArcComplexCoordinates.symm.toContinuousLinearMap‖ * B := by
  let A := trineArcComplexCoordinates
  have hAξ : ContDiffWithinAt ℝ ∞ (A ∘ ξ) U w := A.contDiff.comp_contDiffWithinAt hξ
  have hpi := iteratedFDerivWithin_finite_components hAξ hU hw k
  have hbound : ‖iteratedFDerivWithin ℝ k (A ∘ ξ) U w‖ ≤ B := by
    rw [hpi, ContinuousMultilinearMap.opNorm_pi]
    exact (pi_norm_le_iff_of_nonneg hB).mpr hscalar
  have hD := A.symm.iteratedFDerivWithin_comp_left (A ∘ ξ) hU hw k
  have hmap : A.symm ∘ (A ∘ ξ) = ξ := by
    funext y
    exact A.symm_apply_apply (ξ y)
  rw [hmap] at hD
  rw [hD]
  exact (A.symm.toContinuousLinearMap.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left hbound (norm_nonneg _))

/-- The complete actual centered native fibre, with its original derivative set. -/
def TrineCoordinateEndAsymptotics (out : Bool) (ξ : Point → TrineArcFibre) (rate : ℝ) : Prop :=
  ∀ k : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ s in (if out then atBot else atTop), ∀ t ∈ T,
    ‖iteratedFDerivWithin ℝ k ξ Floer.closedStrip (s, t)‖ ≤
      C * Real.exp (-rate * |s|)

/-- Scalar physical estimates imply estimates for the entire actual native
coordinate map at the same rate. Only its actual smoothness is used. -/
theorem trineEndCoordinates_asymptotics_of_components
    {out : Bool} {ξ : Point → TrineArcFibre} {rate : ℝ}
    (hsmooth : ∀ᶠ s in (if out then atBot else atTop), ∀ t ∈ T,
      ContDiffWithinAt ℝ ∞ ξ Floer.closedStrip (s, t))
    (hscalar : ∀ i : Fin 3,
      ScalarMixedEndAsymptotics out (fun w ↦ trineArcComplexCoordinates (ξ w) i) rate) :
    TrineCoordinateEndAsymptotics out ξ rate := by
  intro k
  obtain ⟨C₀, hC₀, h₀⟩ := hscalar 0 k
  obtain ⟨C₁, hC₁, h₁⟩ := hscalar 1 k
  obtain ⟨C₂, hC₂, h₂⟩ := hscalar 2 k
  let C := C₀ + C₁ + C₂
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let N := ‖trineArcComplexCoordinates.symm.toContinuousLinearMap‖
  refine ⟨N * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  filter_upwards [hsmooth, h₀, h₁, h₂] with s hsm h0 h1 h2 t ht
  have hscalar' : ∀ i : Fin 3,
      ‖iteratedFDerivWithin ℝ k (fun y ↦ trineArcComplexCoordinates (ξ y) i)
        Floer.closedStrip (s, t)‖ ≤ C * Real.exp (-rate * |s|) := by
    intro i
    fin_cases i
    · exact (h0 t ht).trans (mul_le_mul_of_nonneg_right
        (by dsimp [C]; linarith) (Real.exp_nonneg _))
    · exact (h1 t ht).trans (mul_le_mul_of_nonneg_right
        (by dsimp [C]; linarith) (Real.exp_nonneg _))
    · exact (h2 t ht).trans (mul_le_mul_of_nonneg_right
        (by dsimp [C]; linarith) (Real.exp_nonneg _))
  have h := trineEndCoordinate_jet_bound_of_components (hsm t ht)
    Native.Slice.Block.uniqueDiffOn_closedStrip ht k
    (mul_nonneg hC (Real.exp_nonneg _)) hscalar'
  convert h using 1
  dsimp [N]
  ring

private theorem trineConstantEndCoordinates_eventually_smooth (other input out : Bool)
    (u : C(ChordInterval × ChordInterval, TrineProduct))
    (hu : ContMDiffOn 𝓘(ℝ, Point) I₃ ∞ (stripMap u) Floer.closedStrip)
    (hEnd : ∀ t, u (if out then chordStart else chordFinish, t) = globalArcEndPoint other input) :
    ∀ᶠ s in (if out then atBot else atTop), ∀ t ∈ T,
      ContDiffWithinAt ℝ ∞
        (fun w ↦ trineConstantEndCoordinates other input (stripMap u w))
        Floer.closedStrip (s, t) := by
  obtain ⟨R, hR, hcoord, hmap, hball⟩ :=
    exists_trineConstantEndCoordinates_smooth_tail other input out u hu hEnd
      (r := 1) zero_lt_one
  have hev : ∀ᶠ s in (if out then atBot else atTop),
      ∀ t : ℝ, (s, t) ∈ trineConstantEndTail out R := by
    cases out
    · exact (eventually_gt_atTop R).mono fun s hs t ↦ hs
    · exact (eventually_lt_atBot (-R)).mono fun s hs t ↦ hs
  filter_upwards [hev] with s hs t ht
  have hmem : trineConstantEndTail out R ∩ Floer.closedStrip ∈
      𝓝[Floer.closedStrip] (s, t) :=
    inter_mem
      (mem_nhdsWithin_of_mem_nhds ((isOpen_trineConstantEndTail out R).mem_nhds (hs t)))
      self_mem_nhdsWithin
  exact (hcoord (s, t) ⟨hs t, ht⟩).mono_of_mem_nhdsWithin hmem

/-- Actual ordinary and continuation maps have one common nonlinear end rate.
Only their prescribed geometric coefficients and labels are fixed on the tails;
the compact middle remains the original native equation. -/
theorem exists_trineContinuation_uniform_coordinateEnds {ε : ℝ}
    (hε : 0 < ε) (hπ : 2 * ε ≤ Real.pi) :
    ∃ γ > (0 : ℝ), ∀ (A : ContinuationData trineProductForm)
      (lower upper : ChordInterval → Set TrineProduct) (x y : C(ChordInterval, TrineProduct))
      (u : ContinuationStrip A lower upper x y) (other input : Bool → Bool),
      (∀ out, TrineEndPrescription A lower upper ε (other out) (input out) out) →
      (∀ out t, u.map (if out then chordStart else chordFinish, t) =
        globalArcEndPoint (other out) (input out)) →
      ∀ out, TrineCoordinateEndAsymptotics out
        (fun w ↦ trineConstantEndCoordinates (other out) (input out) (stripMap u.map w)) γ := by
  obtain ⟨γ, hγ, hscalar⟩ := exists_trineScalarEnd_uniform_mixedAsymptotics hε hπ
  refine ⟨γ, hγ, fun A lower upper x y u other input hpresc hEnd out ↦ ?_⟩
  obtain ⟨a, ha, hdata⟩ := exists_trineScalarEndData_of_continuation ε
    (other out) (input out) out u (hpresc out) (hEnd out)
  apply trineEndCoordinates_asymptotics_of_components
    (trineConstantEndCoordinates_eventually_smooth (other out) (input out) out u.map u.smooth (hEnd out))
  intro i
  have hmap : trineScalarEndMap (other out) (input out) u.map i =
      fun w ↦ trineArcComplexCoordinates
        (trineConstantEndCoordinates (other out) (input out) (stripMap u.map w)) i := by
    funext w
    exact trineScalarEndProjection_apply i _
  simpa only [hmap] using
    hscalar (input out) out a (trineScalarEndMap (other out) (input out) u.map) hdata i

private theorem trineCoordinateEndAsymptotics_chart_cuts {out : Bool}
    {other input : Bool} {u : C(ChordInterval × ChordInterval, TrineProduct)} {rate : ℝ}
    (h : TrineCoordinateEndAsymptotics out
      (fun w ↦ trineConstantEndCoordinates other input (stripMap u w)) rate) :
    ∀ k : ℕ, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ T →
      (if out then s ≤ -R else R ≤ s) →
      ‖iteratedFDerivWithin ℝ k ((trineConstantEndChart other input) ∘ stripMap u)
        S (s, t)‖ ≤ C * Real.exp (-rate * |s|) := by
  intro k
  obtain ⟨C, hC, hjet⟩ := h k
  have hmap : (trineConstantEndChart other input) ∘ stripMap u =
      fun w ↦ trineConstantEndCoordinates other input (stripMap u w) := by
    funext w
    exact trineConstantEndChart_apply other input _
  rw [hmap, ← mixed_closedStrip_eq]
  cases out
  · obtain ⟨b, hb⟩ := eventually_atTop.mp hjet
    refine ⟨C, max 0 b, hC, le_max_left _ _, fun s t ht hs ↦ ?_⟩
    exact hb s ((le_max_right 0 b).trans hs) t ht
  · obtain ⟨b, hb⟩ := eventually_atBot.mp hjet
    refine ⟨C, max 0 (-b), hC, le_max_left _ _, fun s t ht hs ↦ ?_⟩
    have hcut : -(max 0 (-b)) ≤ b := by linarith [le_max_right 0 (-b)]
    exact hb s (hs.trans hcut) t ht

/-- Literal all-orders native chart estimates for a compactified continuation
map with its two actual constant end values. -/
def TrineNativeConstantEndAsymptotics
    (u : C(ChordInterval × ChordInterval, TrineProduct))
    (endpoint : Bool → TrineProduct) (rate : ℝ) : Prop :=
  ∀ out : Bool, ∀ x₀ : TrineProduct, ∀ K : Set ℝ, IsCompact K → K ⊆ T →
    (∀ t ∈ K, endpoint out ∈ (extChartAt I₃ x₀).source) → ∀ k : ℕ,
      ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ K →
        (if out then s ≤ -R else R ≤ s) →
        stripMap u (s, t) ∈ (extChartAt I₃ x₀).source ∧
          ‖iteratedFDerivWithin ℝ k
            (fun z : Point ↦ extChartAt I₃ x₀ (stripMap u z) -
              extChartAt I₃ x₀ (endpoint out)) Floer.closedStrip (s, t)‖ ≤
            C * Real.exp (-rate * |s|)

/-- Every actual prescribed continuation family has one common positive rate
in arbitrary native chord charts, including both trace edges and all orders. -/
theorem exists_trineContinuation_uniform_nativeAsymptotics {ε : ℝ}
    (hε : 0 < ε) (hπ : 2 * ε ≤ Real.pi) :
    ∃ γ > (0 : ℝ), ∀ (A : ContinuationData trineProductForm)
      (lower upper : ChordInterval → Set TrineProduct) (x y : C(ChordInterval, TrineProduct))
      (u : ContinuationStrip A lower upper x y) (other input : Bool → Bool),
      (∀ out, TrineEndPrescription A lower upper ε (other out) (input out) out) →
      (∀ out t, u.map (if out then chordStart else chordFinish, t) =
        globalArcEndPoint (other out) (input out)) →
      TrineNativeConstantEndAsymptotics u.map
        (fun out ↦ globalArcEndPoint (other out) (input out)) γ := by
  obtain ⟨γ, hγ, hcoord⟩ := exists_trineContinuation_uniform_coordinateEnds hε hπ
  refine ⟨γ, hγ, fun A lower upper x y u other input hpresc hEnd ↦ ?_⟩
  have h := hcoord A lower upper x y u other input hpresc hEnd
  apply Floer.V4.compactified_constantEnds_ambient_decay (W := TrineArcFibre)
    u.map u.smooth (fun out ↦ globalArcEndPoint (other out) (input out)) hEnd γ hγ
  intro out
  exact ⟨trineConstantEndChart (other out) (input out),
    trineConstantEndPoint_mem_chart_source _ _, trineConstantEndChart_at_chord _ _,
    by simpa only [mixed_prod_eq] using trineCoordinateEndAsymptotics_chart_cuts (h out)⟩

/-- Every actual ordinary strip for prescribed mixed end data satisfies the
literal native all-orders chord asymptotics. The rate precedes all data and
solutions with the fixed endpoint Hamiltonian scale. -/
theorem exists_trinePrescribed_uniform_nativeAsymptotics {ε : ℝ}
    (hε : 0 < ε) (hπ : 2 * ε ≤ Real.pi) :
    ∃ γ > (0 : ℝ), ∀ (B : StripData trineProductForm)
      (inputEnd outputEnd : HamiltonianChord B globalTrine globalEquators)
      (u : Strip B inputEnd outputEnd) (other input : Bool → Bool),
      (∀ out, TrineEndPrescription (ContinuationData.ofStripData B)
        (fun _ ↦ globalTrine) (fun _ ↦ globalEquators) ε (other out) (input out) out) →
      (∀ out t, (if out then outputEnd else inputEnd).val t =
        globalArcEndPoint (other out) (input out)) →
      NativeInterface.ExponentialChordAsymptotics B u γ := by
  obtain ⟨γ, hγ, hcoords⟩ := exists_trineContinuation_uniform_coordinateEnds hε hπ
  refine ⟨γ, hγ, fun B inputEnd outputEnd u other input hpresc hEnd ↦ ?_⟩
  have hmapEnd : ∀ out t, u.map (if out then chordStart else chordFinish, t) =
      globalArcEndPoint (other out) (input out) := by
    intro out t
    cases out
    · exact (u.atInput t).trans (hEnd false t)
    · exact (u.atOutput t).trans (hEnd true t)
  have hcoord := hcoords (ContinuationData.ofStripData B) (fun _ ↦ globalTrine)
    (fun _ ↦ globalEquators) inputEnd.val outputEnd.val u.toContinuation other input hpresc hmapEnd
  apply Floer.V4.exponentialChordAsymptotics_of_constant_coordinates (W := TrineArcFibre) u γ hγ
  intro out
  refine ⟨trineConstantEndChart (other out) (input out), ?_, ?_, ?_, ?_⟩
  · intro t
    exact (hEnd out t).trans (hEnd out chordStart).symm
  · rw [hEnd out chordStart]
    exact trineConstantEndPoint_mem_chart_source _ _
  · rw [hEnd out chordStart]
    exact trineConstantEndChart_at_chord _ _
  · simpa only [mixed_prod_eq, Strip.toContinuation_map] using
      trineCoordinateEndAsymptotics_chart_cuts (hcoord out)

end JainFirst.Pairwise.TrineAmbient
