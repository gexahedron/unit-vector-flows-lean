module
public import JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Interfaces
public import JainFirst.Unconditional.MovingTotalHomotopy.Smooth
public import JainFirst.Unconditional.MovingTotalHomotopy.Value
public import JainFirst.Unconditional.MovingTotalHomotopy.TwoSides
public import JainFirst.Unconditional.MovingTotalHomotopy.Rays

/-! Turn the selected coherent corrections into continuous native tails with the same coverage. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.MovingChainMaps

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingValueUniqueness
  JainFirst.Unconditional.ContinuationSmoothRecovery
  JainFirst.Unconditional.ContinuationLimitUniqueness
  JainFirst.Unconditional.MovingTotalHomotopy

set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {preglue : ℝ → C(ChordInterval × ChordInterval, M)}
  {T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue}

def Corrected (S : SuppliedCorrections T) (R : ℝ) (hr : S.threshold ≤ R) : C(Square,M) :=
  (T.frames R (S.start_le.trans hr)).tube.map (S.correction R hr)

def IsNativeEnergy
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) : Prop :=
  ∀ R (hR : T.start ≤ R),
    let W := T.frames R hR
    ∀ x : StripW1p δ W.planes 4, x ∈ W.tube.region →
      ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap (W.tube.map x)) Floer.closedStrip →
      (∀ z ∈ Floer.openStrip,
        mfderiv 𝓘(ℝ,Point) I (stripMap (W.tube.map x)) z (1,0) +
          K.complexStructure.tangentEndomorphism (z,stripMap (W.tube.map x) z)
            (continuationTimeDerivative K (W.tube.map x) z) = 0) →
      IntegrableOn (continuationDensity K (W.tube.map x)) Floer.openStrip

def Coherent (S : SuppliedCorrections T) : Prop :=
  (∀ R (h : S.threshold ≤ R), S.correction R h ∈ (T.frames R (S.start_le.trans h)).tube.region) ∧
  ∃ (N : ℝ) (hN : S.threshold ≤ N),
    Continuous (fun R : Ici N ↦ Corrected S R.val (hN.trans R.property))

def CoveredRay (K : ContinuationData form) (lower upper : ChordInterval → Set M)
    (input output : C(ChordInterval,M)) (e : Bool) (x y : C(Square,M)) (E : ℝ) : Prop :=
  ∃ g : ℝ → ContinuationStrip K lower upper input output,
    (∀ᶠ R in atTop, ContinuousAt (fun t ↦ (g t).map) R) ∧
    Follows (fun t ↦ (g t).map) e x y ∧
    ∀ (u : ℕ → ContinuationStrip K lower upper input output) (l : ℕ → ℝ),
      Tendsto l atTop (if e then atTop else atBot) →
      SmoothReading (I := I) (fun n ↦ (u n).map) (fun _ ↦ 0) x →
      SmoothReading (I := I) (fun n ↦ (u n).map) l y →
      Tendsto (fun n ↦ (u n).energy) atTop (𝓝 E) →
      Hit (fun t ↦ (g t).map) (fun n ↦ (u n).map)

theorem coherent_ray
    (hω : form.IsNondegenerate) (hδ : 0 ≤ δ) (hIso : Isometry incl)
    (hreg : FamilySmoothRecovery T) (hE : IsNativeEnergy T)
    (S : SuppliedCorrections T) (hco : Coherent S)
    {e : Bool} {x y : C(Square,M)} {E : ℝ}
    (ht : Follows preglue e x y)
    (hcover : ∀ (u : ℕ → ContinuationStrip K lower upper input output) (l : ℕ → ℝ),
      Tendsto l atTop (if e then atTop else atBot) →
      SmoothReading (I := I) (fun n ↦ (u n).map) (fun _ ↦ 0) x →
      SmoothReading (I := I) (fun n ↦ (u n).map) l y →
      Tendsto (fun n ↦ (u n).energy) atTop (𝓝 E) →
      ∀ B : ℝ, ∀ᶠ n in atTop, ∃ R ≥ B, ∃ hr : S.threshold ≤ R, Corrected S R hr = (u n).map) :
    CoveredRay K lower upper input output e x y E := by
  obtain ⟨hmem,N,hN,hc⟩ := hco
  have hn (R : Ici N) : ∃ w : ContinuationStrip K lower upper input output,
      w.map = Corrected S R.val (hN.trans R.property) := by
    let W := T.frames R.val (S.start_le.trans (hN.trans R.property))
    let z := S.correction R.val (hN.trans R.property)
    have hz : z ∈ W.tube.region := hmem _ _
    have hz' : W.sectionMap z = 0 := S.correction_zero _ _
    have hm := hreg _ _ z hz hz'
    have he := equation_of_smooth_zero W hω hδ hz hz' hm.smooth
    exact ⟨⟨W.tube.map z,fun t ↦ (hm.ends t).1,fun t ↦ (hm.ends t).2,
      fun t ↦ (hm.boundary t).1,fun t ↦ (hm.boundary t).2,hm.smooth,he,
      hE _ _ z hz hm.smooth he⟩,rfl⟩
  choose v hv using hn
  let a : ℝ → Ici N := fun R ↦ ⟨max N R,le_max_left _ _⟩
  have ha : Continuous a := (continuous_const.max continuous_id).subtype_mk _
  let g := v ∘ a
  have hg (R : ℝ) (h : N ≤ R) :
      (g R).map = Corrected S R (hN.trans h) := by
    have hh : a R = (⟨R,h⟩ : Ici N) := Subtype.ext (max_eq_right h)
    exact (congrArg (fun t ↦ (v t).map) hh).trans (hv _)
  have hc' : Continuous (fun t ↦ (g t).map) :=
    (hc.comp ha).congr fun t ↦ (hv (a t)).symm
  refine ⟨g,Eventually.of_forall (fun _ ↦ hc'.continuousAt),ht.close ?_,?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨r,hr,hd⟩ := uniform_correction T.coefficients hIso hδ hε
    filter_upwards [eventually_ge_atTop N,S.normBound_tendsto.eventually (gt_mem_nhds hr)]
      with R hR hb
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,hg R hR]
    exact hd (T.frames R _) _ (hmem _ _) ((S.correction_norm_le _ _).trans_lt hb)
  intro u l hl hx hy hlim B
  filter_upwards [hcover u l hl hx hy hlim (max B N)] with n h
  obtain ⟨R,hR,_,he⟩ := h
  exact ⟨R,(le_max_left _ _).trans hR,(hg R ((le_max_right _ _).trans hR)).trans he⟩

end JainFirst.Unconditional.MovingChainMaps
