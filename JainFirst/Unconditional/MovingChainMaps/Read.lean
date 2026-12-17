module
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.RealJets
public import JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence
public import JainFirst.Unconditional.FixedContinuationFiniteness.EnergySum
public import JainFirst.Unconditional.MovingTotalHomotopy.Punctures
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ConcentrationToPaperDiscs

public import JainFirst.Unconditional.ContinuationChordMatching.Energy
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedOrderedEnergyBudget
import all JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingGraphCore
import all JainFirst.Floer.ContinuationCore
import all JainFirst.StripCompactnessRescaling

/-! Read the entire closed strip at the original centres after charge has been exhausted. -/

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

theorem smooth_of_real {w : ℕ → C(Square,M)} {a : ℕ → ℝ} {v : C(Square,M)} {g : Point → M}
    (he : EqOn (stripMap v) g closedStrip)
    (hv : TendstoLocallyUniformlyOn (fun n ↦ stripMap (compactStripShift (a n) (w n)))
      g atTop closedStrip)
    (hj : ∀ p k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k
        (extChartAt I p ∘ stripMap (compactStripShift (a n) (w n))) closedStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ g) closedStrip) atTop
      (closedStrip ∩ g ⁻¹' (extChartAt I p).source)) : SmoothReading (I := I) w a v := by
  constructor
  · intro K hK hs
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 (hv.mono hs)
    refine (hu.congr_right (he.symm.mono hs)).congr (Eventually.of_forall fun n z _ ↦ ?_)
    rw [stripMap_compactStripShift]
    exact congrArg (stripMap (w n)) (Prod.ext rfl (add_zero _).symm)
  · intro p K hK hs k
    have hK' : K ⊆ closedStrip ∩ g ⁻¹' (extChartAt I p).source := by
      intro q hq
      exact ⟨(hs hq).1,show g q ∈ _ from he (hs hq).1 ▸
        (show stripMap v q ∈ (extChartAt I p).source from (hs hq).2)⟩
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
      ((hj p k).mono hK')
    exact hu.congr_right fun _ hz ↦ iteratedFDerivWithin_congr
      (fun _ hx ↦ congrArg (extChartAt I p) (he hx).symm) (hs hz).1 k

theorem smooth_central (hz : Zc = ∅) :
    SmoothReading (I := I) (fun n ↦ (u (S.subsequence n)).map) (fun _ ↦ 0)
      C.central.strip.map := by
  refine smooth_of_real (g := vc) (fun q hq ↦ C.central.agrees q ⟨hq,?_⟩) ?_ ?_
  · simp [hz,physicalPunctures]
  · simpa only [compactStripShift_zero,hz,physicalPunctures,Finset.image_empty,Finset.coe_empty,
      compl_empty,inter_univ] using C.central.level.2.2.2.2.1
  · intro p k
    simpa only [compactStripShift_zero,hz,physicalPunctures,Finset.image_empty,Finset.coe_empty,
      compl_empty,inter_univ] using C.central.level.2.2.2.2.2.2.2.2.2 p k

open JainFirst.StripCompactness

theorem smooth_escaping (i : {j // j ≠ S.zeroIndex}) (hz : (C.level i).Z = ∅) :
    SmoothReading (I := I) (fun n ↦ (u (S.subsequence n)).map)
      (S.centre i.val) (C.level i).strip.map := by
  let L := C.level i
  have he : EqOn (stripMap L.strip.map) (realRead L.v) closedStrip := by
    intro q hq
    exact L.agrees q ⟨hq,by simp [L,hz]⟩
  let w := fun n ↦ stripMap (compactStripShift (S.centre i.val n) (u (S.subsequence n)).map)
  have hc : complexUnpunctured L.Z = complexStrip := by simp [L,hz,complexUnpunctured]
  refine smooth_of_real he ?_ ?_
  · have hm : MapsTo Complex.equivRealProdCLM.symm closedStrip (complexUnpunctured L.Z) := by
      rw [hc]
      intro q hq
      change (Complex.equivRealProdCLM.symm q).im ∈ Icc (0 : ℝ) 1
      simpa only [Complex.equivRealProdCLM_symm_apply_im] using
        (show q.2 ∈ Icc (0 : ℝ) 1 from hq)
    have h := L.profile.limit.2.2.1.comp Complex.equivRealProdCLM.symm hm Complex.equivRealProdCLM.symm.continuous.continuousOn
    have hw (n : ℕ) : shiftedComplexMap (u (S.subsequence n)) (S.centre i.val n) ∘ Complex.equivRealProdCLM.symm
        = w n := by
      funext q
      simp only [w,shiftedComplexMap,comp_apply,ContinuousLinearEquiv.apply_symm_apply]
    simp only [hw] at h
    exact h
  · intro p k
    have h : realRead L.v ∘ Complex.equivRealProdCLM = L.v := by
      funext z
      simp only [realRead,comp_apply,ContinuousLinearEquiv.symm_apply_apply]
    apply real_strip_jets_of_complex (f := fun n ↦ extChartAt I p ∘ w n)
      (g := extChartAt I p ∘ realRead L.v) inter_subset_left k
    simp only [comp_assoc,h]
    refine (L.profile.limit.2.2.2.2.2.2 p k).mono ?_
    intro z hz'
    refine ⟨hc.symm ▸ (show z ∈ complexStrip from hz'.1),?_⟩
    change L.v z ∈ (extChartAt I p).source
    rw [← congrFun h z]
    exact hz'.2

end JainFirst.Unconditional.FixedContinuationFiniteness
