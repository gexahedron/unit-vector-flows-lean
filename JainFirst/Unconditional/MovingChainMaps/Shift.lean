module
public import JainFirst.Unconditional.MovingTotalHomotopy.Recentre
public import JainFirst.Unconditional.FixedContinuationFiniteness.EnergySum
public import JainFirst.Unconditional.MovingTotalHomotopy.Punctures
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ConcentrationToPaperDiscs

public import JainFirst.Unconditional.ContinuationChordMatching.Energy
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedOrderedEnergyBudget
import all JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingGraphCore
import all JainFirst.Floer.ContinuationCore

/-! A fixed change of origin preserves every chart derivative on the closed strip. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationFiniteness

open JainFirst.Floer
open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.EquationPassage
  JainFirst.Unconditional.ContinuationRemovable JainFirst.Unconditional.ContinuationChordMatching

set_option linter.unusedSectionVars false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

  {ends : Bool → StripData form} {lo hi target : Bool → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {F : ContinuationCentreFamily Pred N}
  {S : OrderedCentreRefinement F} {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : Point → M}
  (C : MatchedLevelChain ends lo hi target u S δc δe B χ Zc vc)


open JainFirst.Unconditional.MovingEndInverse

open JainFirst.Unconditional.ContinuationLimitUniqueness
  JainFirst.Unconditional.MovingTotalHomotopy

open scoped Pointwise

private theorem translate_first {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : Point → G) (b : ℝ) (q : Point) :
    fderivWithin ℝ (fun z : Point ↦ f (z.1+b,z.2)) closedStrip q =
      fderivWithin ℝ f closedStrip (q.1+b,q.2) := by
  have he (z : Point) : (z.1+b,z.2) = z + (b,0) := Prod.ext rfl (add_zero _).symm
  have hs : (b,(0:ℝ)) +ᵥ closedStrip = closedStrip := by
    rw [← Set.image_vadd]
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      change 0+q.2 ∈ Width
      rwa [zero_add]
    · intro hz
      refine ⟨(z.1-b,z.2),hz,Prod.ext ?_ (zero_add _)⟩
      change b+(z.1-b) = z.1
      ring
  simp_rw [he]
  rw [fderivWithin_comp_add_right,hs]

theorem translate_jet {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : Point → G) (b : ℝ) (k : ℕ) (q : Point) :
    iteratedFDerivWithin ℝ k (fun z : Point ↦ f (z.1+b,z.2)) closedStrip q =
      iteratedFDerivWithin ℝ k f closedStrip (q.1+b,q.2) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    ext m
    rw [iteratedFDerivWithin_succ_apply_left,iteratedFDerivWithin_succ_apply_left,
      funext ih,translate_first]

theorem recenter_smooth {w : ℕ → C(Square,M)} {a : ℕ → ℝ} {x y : C(Square,M)}
    (hu : SmoothReading (I := I) w a x) {b : ℝ}
    (hb : ∀ s t, y (stripParameter s,t) = x (stripParameter (s+b),t)) :
    SmoothReading (I := I) w (fun n ↦ a n+b) y := by
  refine ⟨recenter_reading hu.values hb,?_⟩
  intro p K hK hs k
  let f : Point → Point := fun z ↦ (z.1+b,z.2)
  have hc : Continuous f := (continuous_fst.add continuous_const).prodMk continuous_snd
  have he : extChartAt I p ∘ stripMap y = fun z : Point ↦
      (extChartAt I p ∘ stripMap x) (z.1+b,z.2) := by
    funext z
    simp only [comp_apply,stripMap,hb]
  have hw (n : ℕ) : extChartAt I p ∘ stripMap (compactStripShift (a n+b) (w n)) =
      fun z : Point ↦ (extChartAt I p ∘ stripMap (compactStripShift (a n) (w n))) (z.1+b,z.2) := by
    funext z
    simp only [comp_apply,stripMap_compactStripShift,show z.1+(a n+b) = z.1+b+a n by ring]
  have hsub : f '' K ⊆ closedStrip ∩ (stripMap x) ⁻¹' (extChartAt I p).source := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨(hs hz).1,?_⟩
    simpa only [mem_preimage,stripMap,hb,f] using (hs hz).2
  have h := Metric.tendstoUniformlyOn_iff.mp (hu.jets p _ (hK.image hc) hsub k)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [h ε hε] with n hn z hz
  rw [hw,he,translate_jet,translate_jet]
  exact hn (f z) (mem_image_of_mem f hz)

end JainFirst.Unconditional.FixedContinuationFiniteness
