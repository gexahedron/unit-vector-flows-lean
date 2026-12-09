module

public import JainFirst.Unconditional.NativeStripChainConvergence.CoordinateJets
public import JainFirst.Unconditional.NativeStripChainConvergence.RelativeClass
public import JainFirst.Unconditional.Extraction.StripChainExtraction
public import JainFirst.Unconditional.Extraction.UnaryStability
public import JainFirst.Floer.NativeStripSelectedConservation
import all JainFirst.Floer.BrokenStrips
import all JainFirst.NativeInterface.V2.UnaryMarkedDataReadback
import all JainFirst.Unconditional.Extraction.LevelChartConvergence

/-! A bubble-free broken strip gives the actual native strip-chain
building: use its ordered translations and its genuine filled levels. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeStripChainConvergence

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.StripCompactness
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
  {a b : O}

omit [IsManifold I ∞ M] in
private theorem stripJetConverges_transferOn
    {F G : ℕ → ℂ → M} {F₀ G₀ : ℂ → M}
    (h : StripJetConverges (I := I) F F₀)
    (hFG : ∀ n, EqOn (F n) (G n) complexStrip) (h₀ : EqOn F₀ G₀ complexStrip) :
    StripJetConverges (I := I) G G₀ := by
  constructor
  · intro K hK hKS
    exact ((h.1 K hK hKS).congr (Eventually.of_forall fun n z hz ↦ hFG n (hKS hz))).congr_right
      (fun z hz ↦ h₀ (hKS hz))
  · intro K hK hKS x hx k
    have hx' (z : ℂ) (hz : z ∈ K) : F₀ z ∈ (extChartAt I x).source := by rw [h₀ (hKS hz)]; exact hx z hz
    refine ((h.2 K hK hKS x hx' k).congr (Eventually.of_forall fun n z hz ↦ ?_)).congr_right
      (fun z hz ↦ ?_)
    · exact iteratedFDerivWithin_congr (fun w hw ↦ congrArg (extChartAt I x) (hFG n hw)) (hKS hz) k
    · exact iteratedFDerivWithin_congr (fun w hw ↦ congrArg (extChartAt I x) (h₀ hw)) (hKS hz) k

/-- A nonempty broken strip written with its ordered chords. -/
def brokenOfLevels {N : ℕ}
    (y : Fin (N + 2) → D.Generators a b)
    (levels : ∀ i : Fin (N + 1), Strip (D.pairData a b) (y i.succ) (y i.castSucc))
    (hNS : ∀ i, (levels i).Nonstationary) :
    BrokenStrip (D := D.pairData a b) (y (Fin.last (N + 1))) (y 0) :=
  ⟨N + 1, y, rfl, rfl, levels, hNS⟩

/-- Native configurations filled at exactly the original levels of the
written broken strip, without selecting a new limiting chain. -/
def filledLevels (hMarked : UnaryMarkedStripData D) (d : PolygonDomain 1)
    (ha : IsClosed (L a)) (hb : IsClosed (L b)) {N : ℕ}
    (y : Fin (N + 2) → D.Generators a b)
    (levels : ∀ i : Fin (N + 1), Strip (D.pairData a b) (y i.succ) (y i.castSucc))
    (hNS : ∀ i, (levels i).Nonstationary) : ChainLevels D y :=
  fun i ↦ unaryConfigurationOfStrip D a b (y i.succ) (y i.castSucc) (hMarked a b) d ha hb
    ⟨levels i, hNS i⟩

/-- Read the original bubble-free convergence, unchanged, in the native
full-building carrier. The witnesses of separation are the supplied shifts. -/
theorem fullConverges_filledStripChain_of_breaking (hMarked : UnaryMarkedStripData D)
    (d : PolygonDomain 1) (ha : IsClosed (L a)) (hb : IsClosed (L b)) {N : ℕ}
    (y : Fin (N + 2) → D.Generators a b)
    (levels : ∀ i : Fin (N + 1), Strip (D.pairData a b) (y i.succ) (y i.castSucc))
    (hNS : ∀ i, (levels i).Nonstationary)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0))
    (hs : StripConvergesWithoutBubbles
      (fun m ↦ (unaryConfigurationStrip D a b _ _ (hMarked a b) (u m)).val)
      (brokenOfLevels D y levels hNS)) :
    FullConverges D J ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0) u
      (Quotient.mk _ (stripChainBuilding D J (unaryComponentStable_of_markedStripData hMarked)
        y (filledLevels D hMarked d ha hb y levels hNS))) := by
  let v := filledLevels D hMarked d ha hb y levels hNS
  let conv (m : ℕ) := (unaryConfigurationStrip D a b _ _ (hMarked a b) (u m)).val
  have hP : UnaryStripData D a b := unaryStripData_of_marked hMarked a b
  obtain ⟨shift, hOrder, hJet, hE, hC⟩ := hs
  refine fullConverges_stripChain_of_stripJet hP (unaryComponentStable_of_markedStripData hMarked)
    y v u shift (fun e ↦ hOrder e.castSucc e.succ (by simp)) ?_ ?_ ?_
  · intro i
    obtain ⟨hiV, hiD⟩ := hJet i
    refine stripJetConverges_transferOn (stripJetConverges_of_realStripJets (I := I) hiV hiD) ?_ ?_
    · intro m z hz
      have h := (unaryConfigurationStrip_readback D a b _ _ (hMarked a b) (u m)).2.2.2
        (show (z.re + shift i m, z.im) ∈ closedStrip from hz)
      simpa only [levelStripMap, Function.comp_apply, Complex.equivRealProdCLM_apply] using h
    · intro z hz
      have hMap := unaryConfigurationStrip_ofStrip_map D a b (y i.succ) (y i.castSucc)
        (hMarked a b) d ha hb ⟨levels i,hNS i⟩
      change (unaryConfigurationStrip D a b _ _ (hMarked a b) (v i)).val.map = (levels i).map at hMap
      have h := (unaryConfigurationStrip_readback D a b _ _ (hMarked a b) (v i)).2.2.2
        (show (z.re,z.im) ∈ closedStrip from hz)
      rw [hMap] at h
      simpa only [levelStripMap, Function.comp_apply, Complex.equivRealProdCLM_apply, add_zero, brokenOfLevels] using h
  · have hActual : (fun m ↦ (u m).val.2.solution.energy) = fun m ↦ (conv m).energy := by
      funext m
      exact (unaryConfigurationStrip_readback D a b _ _ (hMarked a b) (u m)).2.1.symm
    have hLevels : ∑ i, (v i).val.2.solution.energy = (brokenOfLevels D y levels hNS).energy := by
      unfold BrokenStrip.energy
      apply Finset.sum_congr rfl
      intro i _
      exact (unaryConfigurationOfStrip_readback D a b _ _ (hMarked a b) d ha hb
        ⟨levels i,hNS i⟩).2.2
    rw [hActual, hLevels]
    exact hE
  · filter_upwards [hC] with m hm
    rw [(unaryConfigurationStrip_readback D a b _ _ (hMarked a b) (u m)).2.2.1]
    rw [← stripClassIntoLabels_eq L a b D]
    change stripClassIntoLabels L a b (conv m).polygonClass = _
    change (conv m).polygonClass = (brokenOfLevels D y levels hNS).polygonClass at hm
    rw [hm, BrokenStrip.polygonClass, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(unaryConfigurationStrip_readback D a b _ _ (hMarked a b) (v i)).2.2.1]
    rw [← stripClassIntoLabels_eq L a b D]
    apply congrArg (stripClassIntoLabels L a b)
    have hMap := unaryConfigurationStrip_ofStrip_map D a b (y i.succ) (y i.castSucc)
      (hMarked a b) d ha hb ⟨levels i,hNS i⟩
    change (unaryConfigurationStrip D a b _ _ (hMarked a b) (v i)).val.map = (levels i).map at hMap
    exact Strip.polygonClass_eq_of_map_eq (levels i) _ hMap.symm

end JainFirst.Unconditional.NativeStripChainConvergence

/-- info: 'JainFirst.Unconditional.NativeStripChainConvergence.fullConverges_filledStripChain_of_breaking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripChainConvergence.fullConverges_filledStripChain_of_breaking
