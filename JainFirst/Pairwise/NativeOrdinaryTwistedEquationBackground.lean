module

public import JainFirst.Pairwise.NativeOrdinaryTwistedEquationCoefficients
public import JainFirst.Analysis.BoundedOpenComposition
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourcePlanes
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain

/-!
The actual retained coefficient section and the stable finite feature
background describe the identical chart and all three original true
jet slots. Transverse clamping is only extension from the closed
strip, not a change to any feature on the original measure space.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue JainFirst.Analysis
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open Unconditional.StageGluing.Frames.Transport (transpose_mul_self_of_mem)
open Unconditional.StageGluing.Frames.BaseNeck (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "D" => Dart E
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Raw" => D → Fin 3 → ℝ
local notation "Rot" => D → M₃
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jet" => RoundGraphSpatialJetFeatures E
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "q₀" => ((chordStart, chordStart) : Square)
local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)
local notation "B" R:max => W.restored (R : ℝ) (Subtype.property R)

local instance ordinaryFiniteDimensionalJet : FiniteDimensional ℝ Jet := by
  let : FiniteDimensional ℝ M₃ := Matrix.finiteDimensional
  let : FiniteDimensional ℝ Rot := inferInstance
  let : FiniteDimensional ℝ Raw := inferInstance
  let : FiniteDimensional ℝ Features := by
    change FiniteDimensional ℝ (ℝ × (Raw × Rot))
    infer_instance
  change FiniteDimensional ℝ (Features × (Features × Features))
  infer_instance

local instance : ProperSpace Jet := FiniteDimensional.proper ℝ Jet

local instance : ProperSpace (Jet × Rot) := by
  let : FiniteDimensional ℝ M₃ := Matrix.finiteDimensional
  let : FiniteDimensional ℝ Rot := inferInstance
  exact FiniteDimensional.proper ℝ (Jet × Rot)

private theorem ordinaryCore_eq_of_maps {m n : MixedStageCompatibleCoreMap G stage}
    (h : m.map = n.map) : m = n := by
  cases m
  cases n
  cases h
  rfl

private theorem ordinarySphereTransport_eq_of_matrices {U : C(Square, UnitSphere)}
    {l r : SphereStripTransport U} (h : ∀ q : Square, l.matrix q = r.matrix q) : l = r := by
  have hm : l.matrix = r.matrix := ContinuousMap.ext h
  cases l
  cases r
  cases hm
  rfl

private theorem ordinaryTransport_eq_of_matrices {U : C(Square, D → UnitSphere)}
    {l r : StripProductTransport U}
    (h : ∀ d : D, ∀ q : Square, (l.coords d).matrix q = (r.coords d).matrix q) : l = r := by
  have hc : l.coords = r.coords := funext fun d ↦ ordinarySphereTransport_eq_of_matrices (h d)
  cases l
  cases r
  cases hc
  rfl

/-- All readouts use the same old geometry. State this transfer
simultaneously for the background and both finite coefficient functions. -/
theorem restoredCoefficients_eq_neckCore (R : NeckRay W) (z : Point)
    (hz : z ∈ Floer.closedStrip) (x : Fibre) :
    (B R).coefficientSection.background z = neckJet W R z ∧
    mixedStageCompatibleCoreSpatialPrincipal G φ (B R).auxiliaryAxes
      (FullPhysicalPreglue.core G ((B R).construction.physical G φ P)) (P.data stage).complexStructure
      ((B R).coefficientSection.background z, x) =
        mixedStageCompatibleCoreSpatialPrincipal G φ W.axes (neckCore W R) (P.data stage).complexStructure (neckJet W R z, x) ∧
    mixedStageCompatibleCoreSpatialZerothResidual G φ (B R).auxiliaryAxes
      (FullPhysicalPreglue.core G ((B R).construction.physical G φ P)) (P.data stage).complexStructure
      ((B R).coefficientSection.background z, x) =
        mixedStageCompatibleCoreSpatialZerothResidual G φ W.axes (neckCore W R) (P.data stage).complexStructure
          (neckJet W R z, x) := by
  let m := FullPhysicalPreglue.core G ((B R).construction.physical G φ P)
  have hm : m = neckCore W R := ordinaryCore_eq_of_maps (W.restored_map R.val R.property)
  have ha : (B R).auxiliaryAxes = W.axes := (W.restored_framed R.val R.property).1
  have h := (B R).coefficientSection.background_eq z hz
  rw [h]
  suffices hh : ∀ (m n : MixedStageCompatibleCoreMap G stage) (a b : D → Vec3)
      (L : StripProductTransport (m.straightened a)) (K : StripProductTransport (n.straightened b)),
      m = n → a = b → (∀ d q, (L.coords d).matrix q = (K.coords d).matrix q) →
      mixedStageCompatibleCoreSpatialJetAt G a m L z = mixedStageCompatibleCoreSpatialJetAt G b n K z ∧
      mixedStageCompatibleCoreSpatialPrincipal G φ a m (P.data stage).complexStructure
        (mixedStageCompatibleCoreSpatialJetAt G a m L z, x) =
          mixedStageCompatibleCoreSpatialPrincipal G φ b n (P.data stage).complexStructure
            (mixedStageCompatibleCoreSpatialJetAt G b n K z, x) ∧
      mixedStageCompatibleCoreSpatialZerothResidual G φ a m (P.data stage).complexStructure
        (mixedStageCompatibleCoreSpatialJetAt G a m L z, x) =
          mixedStageCompatibleCoreSpatialZerothResidual G φ b n (P.data stage).complexStructure
            (mixedStageCompatibleCoreSpatialJetAt G b n K z, x) from
    hh m (neckCore W R) (B R).auxiliaryAxes W.axes (B R).transport (T R) hm ha
      (W.restored_transport R.val R.property)
  intro m n a b L K hmn hab hMatrix
  subst n
  subst b
  cases ordinaryTransport_eq_of_matrices hMatrix
  exact ⟨rfl, rfl, rfl⟩

theorem continuousOn_neckJet (R : NeckRay W) : ContinuousOn (neckJet W R) Floer.closedStrip := by
  have hf := contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G W.axes (neckCore W R) (T R)
  have hd := hf.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)
  exact (hf.continuousOn.prodMk ((hd.clm_apply (continuousOn_const (c := ((1, 0) : Point)))).prodMk
    (hd.clm_apply (continuousOn_const (c := ((0, 1) : Point)))))).congr (fun _ _ ↦ rfl)

/-- Actual strip jet and its constant exterior corner matrix, extended
transversely by the same clamp used for weighted value readout. -/
def combinedClosedJet (R : NeckRay W) (z : Point) : Jet × Rot :=
  (neckJet W R (closedStripValuePoint z).val, cornerMatrices G φ W R)

theorem continuous_combinedClosedJet (R : NeckRay W) :
    Continuous (combinedClosedJet φ W R) := by
  apply Continuous.prodMk _ continuous_const
  exact (continuousOn_neckJet φ W R).comp_continuous
    (continuous_subtype_val.comp stripValueProjection.continuous)
    (fun z ↦ (closedStripValuePoint z).property)

theorem norm_combinedClosedJet_le (R : NeckRay W) (z : Point) :
    ‖combinedClosedJet φ W R z‖ ≤ max W.frames.bound 3 :=
  norm_prod_le_iff.2 ⟨(W.frames.jet_le R.val R.property _ (closedStripValuePoint z).property).trans
    (le_max_left _ _), (norm_cornerMatrices_le G φ W R).trans (le_max_right _ _)⟩

theorem tendstoUniformly_combinedClosedJet (hW : NeckContinuousFrames W) (a : NeckRay W) :
    TendstoUniformly (combinedClosedJet φ W) (combinedClosedJet φ W a) (𝓝 a) := by
  apply Metric.tendstoUniformly_iff.2
  intro e he
  have hJ := Metric.tendstoUniformlyOn_iff.1 (hW.jet a) e he
  have hC := Metric.tendsto_nhds.1
    (show ContinuousAt (cornerMatrices G φ W) a from (continuous_cornerMatrices G φ W hW).continuousAt) e he
  filter_upwards [hJ, hC] with R hR hRC z
  change max (dist (neckJet W a (closedStripValuePoint z).val) (neckJet W R (closedStripValuePoint z).val))
    (dist (cornerMatrices G φ W a) (cornerMatrices G φ W R)) < e
  exact max_lt (hR _ (closedStripValuePoint z).property) (by rwa [dist_comm])

/-- Bounded uniform profile on the whole closed strip for any fixed
continuous function of the actual finite raw feature data. -/
def boundedClosedJetProfile {Y : Type} [NormedAddCommGroup Y] (H : Jet × Rot → Y)
    (hH : Continuous H) (R : NeckRay W) : Point →ᵇ Y := by
  let K := closedBall (0 : Jet × Rot) (max W.frames.bound 3)
  have hK : IsCompact K := isCompact_closedBall _ _
  let hbound := hK.bddAbove_image hH.norm.continuousOn
  let M := Classical.choose hbound
  have hM := Classical.choose_spec hbound
  have hm (z : Point) : combinedClosedJet φ W R z ∈ K := by
    simpa only [K, mem_closedBall, dist_zero_right] using (norm_combinedClosedJet_le φ W R z)
  exact BoundedContinuousFunction.ofNormedAddCommGroup (H ∘ combinedClosedJet φ W R)
    (hH.comp (continuous_combinedClosedJet φ W R)) M (fun z ↦ hM (mem_image_of_mem _ (hm z)))

@[simp] theorem boundedClosedJetProfile_apply {Y : Type} [NormedAddCommGroup Y] (H : Jet × Rot → Y)
    (hH : Continuous H) (R : NeckRay W) (z : Point) :
    boundedClosedJetProfile φ W H hH R z = H (combinedClosedJet φ W R z) := rfl

theorem continuous_boundedClosedJetProfile {Y : Type} [NormedAddCommGroup Y]
    (hW : NeckContinuousFrames W) (H : Jet × Rot → Y) (hH : Continuous H) :
    Continuous (boundedClosedJetProfile φ W H hH) := by
  rw [continuous_iff_continuousAt]
  intro a
  apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.2
  apply Metric.tendstoUniformly_iff.2
  intro e he
  let K := closedBall (0 : Jet × Rot) (max W.frames.bound 3)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hm (R : NeckRay W) (z : Point) : combinedClosedJet φ W R z ∈ K := by
    simpa only [K, mem_closedBall, dist_zero_right] using (norm_combinedClosedJet_le φ W R z)
  obtain ⟨η, hη, hsmall⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hH.continuousOn) e he
  filter_upwards [Metric.tendstoUniformly_iff.1 (tendstoUniformly_combinedClosedJet φ W hW a) η hη]
    with R hR z
  simpa only [boundedClosedJetProfile_apply] using hsmall _ (hm a z) _ (hm R z) (hR z)

def closedJetReferenceFeature (a : NeckRay W) (p : Jet × Rot) : Jet :=
  rightMultiplyFrameJets (fun d ↦ (p.2 d)ᵀ * (T a).matrixMap q₀ d) p.1

theorem continuous_closedJetReferenceFeature (a : NeckRay W) :
    Continuous (closedJetReferenceFeature φ W a) := by
  have hRot : ∀ d : D, Continuous (fun p : Jet × Rot ↦ (p.2 d)ᵀ * (T a).matrixMap q₀ d) :=
    fun d ↦ (((continuous_apply d).comp continuous_snd).matrix_transpose.mul continuous_const)
  have aux {h : Jet × Rot → Features} (hc : Continuous h) :
      Continuous (fun p : Jet × Rot ↦
        rightMultiplyFrameFeatures (fun d ↦ (p.2 d)ᵀ * (T a).matrixMap q₀ d) (h p)) := by
    simp only [rightMultiplyFrameFeatures_apply]
    exact (continuous_fst.comp hc).prodMk ((continuous_fst.comp (continuous_snd.comp hc)).prodMk
      (continuous_pi fun d ↦ (((continuous_apply d).comp (continuous_snd.comp
        (continuous_snd.comp hc)))).mul (hRot d)))
  exact (aux (continuous_fst.comp continuous_fst)).prodMk
    ((aux (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
      (aux (continuous_snd.comp (continuous_snd.comp continuous_fst))))

/-- The same actual coefficient background, now in a single fixed
finite chart formula. Its BCF norm is the full-strip sup norm. -/
def fixedReferenceBackground (a R : NeckRay W) : Point →ᵇ Jet :=
  boundedClosedJetProfile φ W (closedJetReferenceFeature φ W a) (continuous_closedJetReferenceFeature φ W a) R

theorem continuous_fixedReferenceBackground (hW : NeckContinuousFrames W) (a : NeckRay W) :
    Continuous (fixedReferenceBackground φ W a) :=
  continuous_boundedClosedJetProfile φ W hW (closedJetReferenceFeature φ W a)
    (continuous_closedJetReferenceFeature φ W a)

theorem fixedReferenceBackground_apply (a R : NeckRay W) (z : Point) (hz : z ∈ Floer.closedStrip) :
    fixedReferenceBackground φ W a R z = fixedReferenceJet φ W a R (neckJet W R z) := by
  rw [fixedReferenceBackground, boundedClosedJetProfile_apply]
  change rightMultiplyFrameJets (fixedReferenceMatrices W a R) (neckJet W R (closedStripValuePoint z).val) = _
  rw [closedStripValuePoint_coe hz]; rfl

theorem fixedReferenceMatrices_self (a : NeckRay W) : fixedReferenceMatrices W a a = fun _ ↦ 1 := by
  funext d
  exact transpose_mul_self_of_mem ((T a).coords d |>.orthogonal q₀)

theorem fixedReferenceBackground_self (a : NeckRay W) (z : Point) :
    fixedReferenceBackground φ W a a z = neckJet W a (closedStripValuePoint z).val := by
  rw [fixedReferenceBackground, boundedClosedJetProfile_apply]
  change rightMultiplyFrameJets (fixedReferenceMatrices W a a) (neckJet W a (closedStripValuePoint z).val) = _
  simp [fixedReferenceMatrices_self φ W a, rightMultiplyFrameJets_apply, rightMultiplyFrameFeatures_apply]

/-- At the reference parameter the entire (closed) range of the exact
finite background at zero belongs to the single smooth open domain. -/
theorem closure_range_fixedReferenceBackground_zero (a : NeckRay W) :
    closure (range (fixedReferenceBackground φ W a a)) ×ˢ ({(0 : Fibre)} : Set Fibre) ⊆
      fixedReferenceCoefficientDomain φ W a := by
  let S := range (mixedStageCompatibleCoreSpatialFeatures G W.axes (neckCore W a) (T a))
  have hS : IsCompact S := isCompact_range (mixedStageCompatibleCoreSpatialFeatures G W.axes (neckCore W a) (T a)).continuous
  have hclose : IsClosed ((Prod.fst : Jet → Features) ⁻¹' S) :=
    hS.isClosed.preimage continuous_fst
  have hsub : range (fixedReferenceBackground φ W a a) ⊆ (Prod.fst : Jet → Features) ⁻¹' S := by
    rintro _ ⟨z, rfl⟩
    rw [fixedReferenceBackground_self]
    exact mem_range_self (stripParameter ((closedStripValuePoint z).val.1),
      chordParameter ((closedStripValuePoint z).val.2))
  intro q hq
  have h := closure_minimal hsub hclose hq.1
  obtain ⟨w, hw⟩ := h
  change (q.1.1, cornerTwist (T a) q.2) ∈
    mixedStageCompatibleCoreSpatialCoefficientDomain G φ W.axes (neckCore W a)
  rw [show q.2 = 0 from hq.2, map_zero, ← hw]
  let p := (mixedStageCompatibleCoreSpatialFeatures G W.axes (neckCore W a) (T a) w, (0 : Fibre))
  let F := mixedStageCompatibleCoreSpatialAmbient G φ W.axes (neckCore W a)
  change Injective (fiberDerivative F p) ∧ F p ∈ sphereProductAmbientOpen D
  refine ⟨mixedStageCompatibleCoreSpatialFiberDerivative_center_injective G φ W.axes
      (neckCore W a) (T a) w, ?_⟩
  change mixedStageCompatibleCoreSpatialAmbient G φ W.axes (neckCore W a)
    (mixedStageCompatibleCoreSpatialFeatures G W.axes (neckCore W a) (T a) w, (0 : Fibre)) ∈
      sphereProductAmbientOpen D
  rw [congrFun (mixedStageCompatibleCoreSpatialAmbient_eq_compactTube G φ W.axes
    (neckCore W a) (T a) w) 0]
  exact sphereProductInclusion_mem_ambientOpen D _

/-- A product finite-feature neighbourhood admits the actual background
and every fixed sufficiently small displacement. Subsequent Hadamard
factorization uses its convex displacement ball. -/
theorem exists_fixedReferenceCoefficientCylinder (a : NeckRay W) :
    ∃ (U : Set Jet) (r : ℝ), IsOpen U ∧ 0 < r ∧
      fixedReferenceBackground φ W a a ∈ boundedCompositionDomain U ∧
      U ×ˢ ball (0 : Fibre) r ⊆ fixedReferenceCoefficientDomain φ W a := by
  let K := closure (range (fixedReferenceBackground φ W a a))
  have hK : IsCompact K := (fixedReferenceBackground φ W a a).isBounded_range.isCompact_closure
  obtain ⟨U, V, hU, hV, hKU, h0V, hp⟩ := generalized_tube_lemma hK isCompact_singleton
    (isOpen_fixedReferenceCoefficientDomain φ W a)
    (closure_range_fixedReferenceBackground_zero φ W a)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds (h0V rfl))
  exact ⟨U, r, hU, hr, hKU, fun _ h ↦ hp ⟨h.1, hball h.2⟩⟩

end JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.restoredCoefficients_eq_neckCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.restoredCoefficients_eq_neckCore
