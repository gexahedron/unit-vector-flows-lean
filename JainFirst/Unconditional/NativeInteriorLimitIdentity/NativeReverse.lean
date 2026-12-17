module

public import JainFirst.Unconditional.NativeInteriorLimitIdentity.QuotientLift
public import JainFirst.Unconditional.NativeInteriorLimitIdentity.BodyValues
public import JainFirst.Unconditional.NativeInteriorLimitIdentity.ClassStability
public import JainFirst.Unconditional.NativeStripChainConvergence.Main
public import JainFirst.Unconditional.NativeStripConvergence.Main
public import JainFirst.Floer.NativeStripC0Smooth
public import JainFirst.Floer.StripQuotientClass
public import JainFirst.NativeStripShiftMass
import all JainFirst.StripCompactnessRescaling
import all JainFirst.NativeInterface.V2.UnaryMarkedDataReadback
import all JainFirst.Unconditional.Extraction.StripChainExtraction

/-! Build a native one-level FullConverges witness from the actual
quotient convergence, once the physical area law on the fixed chords is
identified. The original sequence, domain, equation, labels, energy, and
all chart derivatives enter the full convergence predicate. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorLimitIdentity

open Floer Floer.V4 Floer.UnaryStrip NativeInterface.V2 StripCompactness
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence
  JainFirst.Unconditional.NativeStripChainConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

variable {E H M O W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O} {input output : D.Generators a b}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {j₀ : N₀ → M} {j₁ : N₁ → M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] in
private theorem transfer_jet_eqOn
    {f g : ℕ → ℂ → M} {v w : ℂ → M}
    (h : StripJetConverges (I := I) f v)
    (hF : ∀ n, EqOn (f n) (g n) complexStrip) (hV : EqOn v w complexStrip) :
    StripJetConverges (I := I) g w := by
  refine ⟨fun K hK hKS ↦ ?_,fun K hK hKS x hx k ↦ ?_⟩
  · exact ((h.1 K hK hKS).congr (Eventually.of_forall fun n z hz ↦ hF n (hKS hz))).congr_right
      (fun z hz ↦ hV (hKS hz))
  · have hx' (z : ℂ) (hz : z ∈ K) : v z ∈ (extChartAt I x).source := by
      rw [hV (hKS hz)]
      exact hx z hz
    refine ((h.2 K hK hKS x hx' k).congr (Eventually.of_forall fun n z hz ↦ ?_)).congr_right
      (fun z hz ↦ ?_)
    · exact iteratedFDerivWithin_congr (fun y hy ↦ congrArg (extChartAt I x) (hF n hy)) (hKS hz) k
    · exact iteratedFDerivWithin_congr (fun y hy ↦ congrArg (extChartAt I x) (hV hy)) (hKS hz) k

local notation "U" => D.Configurations ![a,b] (unaryInputs D a b input) output

/-- Reverse implication using the original two-side branes and a
fixed-end energy law for the very same physical strips. -/
theorem oneLevelFullConverges_of_native_quotient_tendsto
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (hω : form.IsSymplectic)
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L a = range j₀) (hL₁ : L b = range j₁)
    (R : SquareNeighborhoodRetracts M W (L a) (L b))
    (hEnergy : ∀ p q : Strip (D.pairData a b) input output,
      p.polygonClass = q.polygonClass → p.energy = q.energy)
    (hU : UnaryComponentStable D J)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a,b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (d : PolygonDomain 1) (u : ℕ → U) (v : U)
    (h : Tendsto (fun n ↦ moduliPoint D ![a,b] (unaryInputs D a b input) output (u n))
      atTop (𝓝 (moduliPoint D ![a,b] (unaryInputs D a b input) output v))) :
    FullConverges D J ![a,b] (unaryInputs D a b input) output u
      (Quotient.mk _ (stripChainBuilding D J hU (N := 0) ![output,input] (singleLevel v))) := by
  have hc₀ : IsCompact (L a) := hL₀ ▸ isCompact_range hj₀.isEmbedding.continuous
  have hc₁ : IsCompact (L b) := hL₁ ▸ isCompact_range hj₁.isEmbedding.continuous
  let Q := unaryConfigurationModuliHomeomorph D a b input output hData d hc₀.isClosed hc₁.isClosed
  let p := unaryConfigurationStrip D a b input output hData
  have hQ : Tendsto (fun n ↦ stripPoint (D.pairData a b) input output (p (u n))) atTop
      (𝓝 (stripPoint (D.pairData a b) input output (p v))) := by
    simpa only [p, Q, Function.comp_def, stripPoint_unaryConfigurationStrip hData input output
      d hc₀.isClosed hc₁.isClosed] using (Q.continuous.tendsto _).comp h
  obtain ⟨c,hMap⟩ := exists_original_shifts_of_native_quotient_tendsto (p ∘ u) (p v) hQ
  let w (n : ℕ) := (p (u n)).val.longitudinalShift (c n)
  let z := (p v).val
  have hBody := oneLevel_real_body_of_compactified_tendsto w z hMap
  have hReal : TendstoLocallyUniformlyOn (fun n ↦ stripMap (w n).map) (stripMap z.map)
      atTop closedStrip := by
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro x _
    refine ⟨closedBall x 1,nhdsWithin_le_nhds (closedBall_mem_nhds _ one_pos),hBody _⟩
  have hJets := nativeStrip_smooth_convergence_of_locallyUniformly hω he he' hj₀ hj₁ hL₀ hL₁ w z hReal
  have hC := oneLevel_classes_eventually_eq_of_compactified_tendsto R hc₀ hc₁ w z hMap
  have hP : UnaryStripData D a b := fun d' ↦ by
    have h := congrArg Sigma.fst (hData d')
    exact h
  refine fullConverges_stripChain_of_stripJet hP hU ![output,input] (singleLevel v)
    u (fun _ ↦ c) (fun i ↦ i.elim0) ?_ ?_ ?_
  · intro i
    have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    obtain rfl : i = 0 := Fin.ext hi
    refine transfer_jet_eqOn (stripJetConverges_of_realStripJets hReal hJets) ?_ ?_
    · intro n q hq
      have hh := (unaryConfigurationStrip_readback D a b input output hData (u n)).2.2.2
        (show (q.re + c n,q.im) ∈ closedStrip from hq)
      change stripMap (w n).map (q.re,q.im) = _
      rw [show (w n).map = compactStripShift (c n) (p (u n)).val.map from Strip.longitudinalShift_map _ _,
        stripMap_compactStripShift]
      simpa only [p, levelStripMap, Function.comp_apply] using hh
    · intro q hq
      have hh := (unaryConfigurationStrip_readback D a b input output hData v).2.2.2
        (show (q.re,q.im) ∈ closedStrip from hq)
      change stripMap z.map (q.re,q.im) = _
      simpa only [z,p,levelStripMap,Function.comp_apply,add_zero,singleLevel,Fin.cases_zero] using hh
  · rw [Fin.sum_univ_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hC] with n hn
    have hw := hEnergy (w n) z hn.1
    have hShift := (p (u n)).val.longitudinalShift_energy (c n)
    exact ((unaryConfigurationStrip_readback D a b input output hData v).2.1).symm.trans
      (hw.symm.trans (hShift.trans (unaryConfigurationStrip_readback D a b input output hData (u n)).2.1))
  · rw [Fin.sum_univ_one]
    filter_upwards [hC] with n hn
    have hShift : (w n).polygonClass = (p (u n)).val.polygonClass :=
      Strip.polygonClass_eq_of_translation (w n) (p (u n)).val (c n) (fun s t ↦ by
        rw [show (w n).map = compactStripShift (c n) (p (u n)).val.map from Strip.longitudinalShift_map _ _,
          compactStripShift_finite])
    change D.configurationClass ![a,b] (unaryInputs D a b input) output (u n) =
      D.configurationClass ![a,b] (unaryInputs D a b input) output v
    rw [(unaryConfigurationStrip_readback D a b input output hData (u n)).2.2.1,
      (unaryConfigurationStrip_readback D a b input output hData v).2.2.1,
      ← stripClassIntoLabels_eq L a b D, ← stripClassIntoLabels_eq L a b D]
    exact congrArg (stripClassIntoLabels L a b) (hShift.symm.trans hn.1)

end JainFirst.Unconditional.NativeInteriorLimitIdentity

/-- info: 'JainFirst.Unconditional.NativeInteriorLimitIdentity.oneLevelFullConverges_of_native_quotient_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorLimitIdentity.oneLevelFullConverges_of_native_quotient_tendsto
