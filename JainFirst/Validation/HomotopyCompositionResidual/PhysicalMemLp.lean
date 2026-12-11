module

public import JainFirst.Validation.HomotopyCompositionResidual.PhysicalAssembly
public import JainFirst.Floer.StripParameterTopology
public import JainFirst.Unconditional.StageGluing.Frames.Transport.Derivative
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-!
Membership of the actual original ambient residual in the old physical
L4 target. At the rails only the within-strip derivative is used to
obtain a continuous representative. It agrees with the native ambient
derivative on the actual open strip, and hence in its original measure.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped Bundle ContDiff ENNReal Manifold

namespace JainFirst.Validation.HomotopyCompositionResidual

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Validation.CompositionWindowFourths

open JainFirst.Unconditional.StageGluing.Frames.Transport (uniqueDiffOn_closedStrip')

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Pt" => (ℝ × ℝ)
local notation "IS" => 𝓘(ℝ, Pt)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "ν" => (Measure.restrict (volume : Measure Pt) openStrip)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Buffer" => (Set.prod (Set.Icc (-2 : ℝ) 2) (Set.Icc (0 : ℝ) 1))
local notation "Core" => (Set.prod (Set.Icc (-1 : ℝ) 1) (Set.Ioo (0 : ℝ) 1))

variable {E H M V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M}

private theorem compactified_values_continuous (U : C(Sq, M)) :
    Continuous (stripMap U) :=
  U.continuous.comp ((continuous_stripParameter.comp continuous_fst).prodMk
    (continuous_projIcc.comp continuous_snd))

/-- Read a tangent vector through the original fixed smooth inclusion,
not through a varying gluing frame. -/
def readTangent (i : M → V) (p : TangentBundle I M) : V :=
  mfderiv I 𝓘(ℝ, V) i p.1 p.2

private theorem continuous_readTangent (i : SmoothEmbedding I 𝓘(ℝ, V) ∞ M V) :
    Continuous (readTangent (I := I) i) := by
  have hT := i.contMDiff.continuous_tangentMap (by simp)
  have hRead : Continuous (fun p : TangentBundle I M ↦
      ((tangentBundleModelSpaceHomeomorph (𝓘(ℝ, V)))
        (tangentMap I 𝓘(ℝ, V) (i : M → V) p)).2) :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph (𝓘(ℝ, V))).continuous.comp hT)
  exact hRead.congr (fun p ↦ by rfl)

private theorem continuousOn_native_withinBundle (U : C(Sq, M))
    (hU : ContMDiffOn IS I ∞ (stripMap U) closedStrip) (v : Pt) :
    ContinuousOn (fun z : Pt ↦
      (⟨stripMap U z, mfderivWithin IS I (stripMap U) closedStrip z v⟩ :
        TangentBundle I M)) closedStrip := by
  let lift : Pt → TangentBundle IS Pt := fun z ↦ ⟨z, v⟩
  have hLift : Continuous lift := by
    have hSmooth : ContMDiff IS (IS).tangent ∞ lift :=
      (contMDiff_vectorSpace_iff_contDiff (V := fun _ : Pt ↦ v)).2 contDiff_const
    exact hSmooth.continuous
  have hDeriv := hU.continuousOn_tangentMapWithin (by simp)
    uniqueDiffOn_closedStrip'.uniqueMDiffOn
  have hMaps : MapsTo lift closedStrip
      (Bundle.TotalSpace.proj ⁻¹' closedStrip : Set (TangentBundle IS Pt)) :=
    fun _ hz ↦ hz
  exact hDeriv.comp hLift.continuousOn hMaps

/-- The continuous closed-strip representative of the original ambient
residual. The nonlinear Hamiltonian term is the actual native JX
direction, with the original sign in the residual. -/
def withinPhysicalResidual (i : M → V) (D : ContinuationData form)
    (U : C(Sq, M)) (z : Pt) : V :=
  let x := stripMap U z
  let d := mfderivWithin IS I (stripMap U) closedStrip z
  readTangent i ⟨x, d (1, 0)⟩ +
    readTangent i ⟨x, D.complexStructure.tangentEndomorphism (z, x) (d (0, 1))⟩ -
    readTangent i ⟨x, continuationHamiltonianDirection D U D.hamiltonian z⟩

private theorem withinPhysicalResidual_eq (i : M → V) (D : ContinuationData form)
    (U : C(Sq, M)) : EqOn (withinPhysicalResidual i D U) (physicalResidual i D U) openStrip := by
  intro z hz
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hn : closedStrip ∈ 𝓝 z := mem_of_superset (hOpen.mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)
  simp only [withinPhysicalResidual, physicalResidual, readTangent,
    mfderivWithin_of_mem_nhds hn, continuationNativeResidual, continuationTimeDerivative,
    continuationHamiltonianDirection, map_add, map_sub, add_sub_assoc]

variable [FiniteDimensional ℝ E]

theorem continuousOn_withinPhysicalResidual (i : SmoothEmbedding I 𝓘(ℝ, V) ∞ M V)
    (hω : form.IsNondegenerate) (D : ContinuationData form) (U : C(Sq, M))
    (hU : ContMDiffOn IS I ∞ (stripMap U) closedStrip) :
    ContinuousOn (withinPhysicalResidual i D U) closedStrip := by
  have hVal := compactified_values_continuous U
  have hi := continuous_readTangent i
  have hs := hi.comp_continuousOn (continuousOn_native_withinBundle U hU (1, 0))
  have hJ := D.complexStructure.contMDiff_tangentEndomorphism.continuous.comp
    (continuous_id.prodMk hVal)
  have hJSub := hJ.comp (continuous_subtype_val : Continuous (Subtype.val : closedStrip → Pt))
  have hDtSub := (continuousOn_native_withinBundle U hU (0, 1)).domRestrict
  have hJt : ContinuousOn (fun z : Pt ↦
      (⟨stripMap U z, D.complexStructure.tangentEndomorphism
        (z, stripMap U z) (mfderivWithin IS I (stripMap U) closedStrip z (0, 1))⟩ :
          TangentBundle I M)) closedStrip :=
    continuousOn_iff_continuous_domRestrict.2 (hJSub.clm_bundle_apply hDtSub)
  have hForce := continuous_continuationHamiltonianDirection hω D U D.hamiltonian hVal
  exact (hs.add (hi.comp_continuousOn hJt)).sub (hi.comp hForce).continuousOn

/-- The two actual fixed reference densities already have their stated
integrability; this uses the genuine Hamiltonian-vector direction. -/
theorem original_referenceFourth_integrable (i : SmoothEmbedding I 𝓘(ℝ, V) ∞ M V)
    (hω : form.IsNondegenerate) (D : ContinuationData form) (U : C(Sq, M))
    (P : ContinuationHamiltonian I M) (δ k : ℝ) :
    IntegrableOn (referenceFourth δ k (physicalDirection i D U P)) referenceWindow volume := by
  have hForce := continuous_continuationHamiltonianDirection hω D U P
    (compactified_values_continuous U)
  have hD : Continuous (physicalDirection i D U P) := (continuous_readTangent i).comp hForce
  have hExp : Continuous (fun q : Pt ↦ Real.exp (4 * δ * (k * q.1))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_fst))
  have hR : Continuous (referenceFourth δ k (physicalDirection i D U P)) :=
    hExp.mul (hD.norm.pow 4)
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  exact (hR.continuousOn.integrableOn_compact hK).mono_set
    (fun _ hz ↦ ⟨hz.1, Ioo_subset_Icc_self hz.2⟩)

/-- Window support and the actual within smoothness give the canonical
MemLp class, with no global ambient-derivative assertion at a rail. -/
theorem original_weightedPhysical_memLp_of_supported_closedStrip
    (i : SmoothEmbedding I 𝓘(ℝ, V) ∞ M V) (hω : form.IsNondegenerate)
    (D : ContinuationData form) (U : C(Sq, M)) (δ : ℝ)
    (hU : ContMDiffOn IS I ∞ (stripMap U) closedStrip)
    {S K : Set Pt} (hmS : MeasurableSet S) (hSK : S ⊆ K)
    (hK : IsCompact K) (hKstrip : K ⊆ closedStrip)
    (hOff : ∀ z ∈ openStrip, z ∉ S → physicalResidual i D U z = 0) :
    MemLp (weightedPhysical δ (physicalResidual i D U)) 4 ν := by
  let G := weightedPhysical δ (withinPhysicalResidual i D U)
  have hWeight : Continuous (fun z : Pt ↦ Real.exp (δ * |z.1|)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)
  have hG : ContinuousOn G K :=
    (hWeight.continuousOn.smul (continuousOn_withinPhysicalResidual i hω D U hU)).mono hKstrip
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hG
  have hMeas : AEStronglyMeasurable G (Measure.restrict ν S) :=
    hG.aestronglyMeasurable_of_subset_isCompact hK hmS hSK
  have hFin : ν S ≠ (∞ : ℝ≥0∞) :=
    ((measure_mono hSK).trans_lt hK.measure_lt_top).ne
  letI : IsFiniteMeasure (Measure.restrict ν S) := isFiniteMeasure_restrict.2 hFin
  have hGmem : MemLp G 4 (Measure.restrict ν S) :=
    MemLp.of_bound hMeas B ((ae_restrict_mem hmS).mono fun z hz ↦ hB z (hSK hz))
  have hInd := (memLp_indicator_iff_restrict hmS.nullMeasurableSet).2 hGmem
  have hAE : S.indicator G =ᵐ[ν] weightedPhysical δ (physicalResidual i D U) := by
    filter_upwards [JainFirst.Floer.openStrip_ae] with z hz
    by_cases hs : z ∈ S
    · rw [indicator_of_mem hs]
      exact congrArg (fun v : V ↦ Real.exp (δ * |z.1|) • v)
        (withinPhysicalResidual_eq i D U hz)
    · rw [indicator_of_notMem hs]
      simp [weightedPhysical, hOff z hz hs]
  exact (memLp_congr_ae hAE).1 hInd

/-- MemLp for the actual original three-support composition preglue.
Seams of U are covered by its supplied genuine #311 closed-strip
smoothness; its literal exterior formulas feed the existing zero
outside the three bands. The compact rectangle is only a finite-
measure/boundedness witness for this fixed T. -/
theorem original_composition_weightedPhysical_memLp
    {A : StripData form} {O K : Set M}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (c : HilbertParameters × HilbertParameters)
    {lo₁ up₁ lo₂ up₂ : ChordInterval → Set M}
    {x g y : C(ChordInterval, M)}
    (u₁ : ContinuationStrip (Kplus.data bplus) lo₁ up₁ g x)
    (u₂ : ContinuationStrip (Kminus.data bminus) lo₂ up₂ y g)
    (i : SmoothEmbedding I 𝓘(ℝ, V) ∞ M V) (hω : form.IsNondegenerate)
    (δ : ℝ) {T : ℝ} (hT : 3 ≤ T) (U : C(Sq, M))
    (hSmooth : ContMDiffOn IS I ∞ (stripMap U) closedStrip)
    (hLeft : ∀ z ∈ closedStrip, z.1 ≤ -1 →
      stripMap U z = stripMap u₁.map (z + (T, 0)))
    (hRight : ∀ z ∈ closedStrip, 1 ≤ z.1 →
      stripMap U z = stripMap u₂.map (z - (T, 0))) :
    MemLp (weightedPhysical δ
      (physicalResidual i (translatedData Kplus Kminus bplus bminus T c) U)) 4 ν := by
  let S := Core ∪ (physicalWindow (-T) ∪ physicalWindow T)
  let R := Icc (-T) (T + 1) ×ˢ Width
  have hM (a : ℝ) : MeasurableSet (physicalWindow a) :=
    ((Homeomorph.addRight (a, (0 : ℝ))).measurableEmbedding).measurableSet_image'
      (measurableSet_Icc.prod measurableSet_Ioo)
  have hmS : MeasurableSet S :=
    (measurableSet_Icc.prod measurableSet_Ioo).union ((hM (-T)).union (hM T))
  have hSK : S ⊆ R := by
    intro z hz
    rcases hz with hz₀ | (hz₁ | hz₂)
    · exact ⟨⟨by linarith [hz₀.1.1], by linarith [hz₀.1.2]⟩,
        Ioo_subset_Icc_self hz₀.2⟩
    · obtain ⟨q, hq, rfl⟩ := hz₁
      have hq' : q ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := hq
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change -T ≤ q.1 + -T
        linarith [hq'.1.1]
      · change q.1 + -T ≤ T + 1
        linarith [hq'.1.2]
      · change q.2 + 0 ∈ Width
        simpa only [add_zero] using Ioo_subset_Icc_self hq'.2
    · obtain ⟨q, hq, rfl⟩ := hz₂
      have hq' : q ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := hq
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change -T ≤ q.1 + T
        linarith [hq'.1.1]
      · change q.1 + T ≤ T + 1
        linarith [hq'.1.2]
      · change q.2 + 0 ∈ Width
        simpa only [add_zero] using Ioo_subset_Icc_self hq'.2
  exact original_weightedPhysical_memLp_of_supported_closedStrip
    i hω (translatedData Kplus Kminus bplus bminus T c) U δ hSmooth
    hmS hSK (isCompact_Icc.prod isCompact_Icc) (fun _ hz ↦ hz.2)
    (original_composition_physical_zero_off_three
      Kplus Kminus bplus bminus c u₁ u₂ i hT U hLeft hRight)

/-- Actual canonical physical L4 class and norm on one original
comparison pair. Neither the reference integrability nor the existence of
the target class is a hypothesis. The held manifold form is nondegenerate.
The chart, cutoffs, end jets, exterior formula, and relative datum are unchanged. -/
theorem original_composition_weightedPhysical_L4
    {A : StripData form} {O K : Set M}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (c : HilbertParameters × HilbertParameters)
    (hH : ∀ t x, A.hamiltonian (t, x) = 0)
    [I.Boundaryless]
    {L₀ L₁ : Set M} (g : HamiltonianChord A L₀ L₁)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ V]
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hψmem : g.val chordStart ∈ ψ.source) (hψzero : ψ (g.val chordStart) = 0)
    (Q₀ Q₁ : Submodule ℝ V)
    (hψ₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (hψ₁ : ψ.toOpenPartialHomeomorph.IsImage L₁ Q₁)
    {lo₁ up₁ lo₂ up₂ : ChordInterval → Set M} {x y : C(ChordInterval, M)}
    (u₁ : ContinuationStrip (Kplus.data bplus) lo₁ up₁ g.val x)
    (u₂ : ContinuationStrip (Kminus.data bminus) lo₂ up₂ y g.val)
    {μ : ℝ} (hμ : 0 < μ)
    (hJets₁ : ContinuationEndJetsAt u₁ false g.val μ)
    (hJets₂ : ContinuationEndJetsAt u₂ true g.val μ)
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (U : ℝ → C(Sq, M))
    (hPre : ∀ᶠ T : ℝ in atTop,
      ContMDiffOn IS I ∞ (stripMap (U T)) closedStrip ∧
      EqOn (stripMap (U T))
        (JainFirst.StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
          (stripMap u₁.map) (stripMap u₂.map) T) Buffer ∧
      ∀ q ∈ Buffer,
        stripMap u₁.map (q + (T, 0)) ∈ ψ.source ∧
        stripMap u₂.map (q - (T, 0)) ∈ ψ.source ∧
        TauCeti.Floer.preglue (fun _ ↦ (0 : V)) (ψ ∘ stripMap u₁.map)
          (ψ ∘ stripMap u₂.map) T q ∈ ψ.target)
    (hExterior : ∀ᶠ T : ℝ in atTop,
      (∀ z ∈ closedStrip, z.1 ≤ -1 → stripMap (U T) z = stripMap u₁.map (z + (T, 0))) ∧
      (∀ z ∈ closedStrip, 1 ≤ z.1 → stripMap (U T) z = stripMap u₂.map (z - (T, 0))))
    (hω : form.IsNondegenerate) :
    ∃ C ≥ (0 : ℝ), 0 < min μ (1 - δ) ∧ ∀ᶠ T : ℝ in atTop,
      ∃ hf : MemLp (weightedPhysical δ (physicalResidual i
          (translatedData Kplus Kminus bplus bminus T c) (U T))) 4 ν,
        ‖hf.toLp (weightedPhysical δ (physicalResidual i
          (translatedData Kplus Kminus bplus bminus T c) (U T)))‖ ≤
            C * Real.exp (-(min μ (1 - δ) * T)) := by
  have hIntL := original_referenceFourth_integrable i hω (Kplus.data bplus)
    u₁.map (Kplus.perturbation c.1) δ (-1)
  have hIntR := original_referenceFourth_integrable i hω (Kminus.data bminus)
    u₂.map (Kminus.perturbation c.2) δ 1
  obtain ⟨C, hC, hRate, hNorm⟩ := original_composition_three_piece_physical_L4
    Kplus Kminus bplus bminus c hH g ψ hψmem hψzero Q₀ Q₁ hψ₀ hψ₁
    u₁ u₂ hμ hJets₁ hJets₂ i hδ₀ hδ₁ U hPre hExterior hIntL hIntR
  refine ⟨C, hC, hRate, ?_⟩
  filter_upwards [hNorm, hPre, hExterior, eventually_ge_atTop (3 : ℝ)] with T hN hp he hT
  have hf := original_composition_weightedPhysical_memLp
    Kplus Kminus bplus bminus c u₁ u₂ i hω δ hT (U T) hp.1 he.1 he.2
  exact ⟨hf, hN hf⟩

end JainFirst.Validation.HomotopyCompositionResidual

/-- info: 'JainFirst.Validation.HomotopyCompositionResidual.original_composition_weightedPhysical_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Validation.HomotopyCompositionResidual.original_composition_weightedPhysical_memLp

/-- info: 'JainFirst.Validation.HomotopyCompositionResidual.original_composition_weightedPhysical_L4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Validation.HomotopyCompositionResidual.original_composition_weightedPhysical_L4
