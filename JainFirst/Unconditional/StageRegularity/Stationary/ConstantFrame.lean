module

public import JainFirst.Unconditional.StageRegularity.Interfaces
public import JainFirst.Floer.V4.PairExistence.StripJetFeatureBackground
public import JainFirst.Floer.V4.PairExistence.FiniteSphereTransport
public import JainFirst.Floer.V4.PairExistence.StripChordDecay
public import JainFirst.Floer.StripParameterTopology
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube

/-!
# Stationary strips: the constant core and its identity frame (package S, part 1)

* `stationary_map_eq_input`: a strip that is not nonstationary is the constant strip over its
  input chord on the whole compactified square.
* `stationary_straightened_eq`: for a datum with the height Hamiltonian its straightened compatible
  core is the constant point `i.val chordStart`.
* `constantStripProductTransport`: the identity rotation transport of a constant compactified map
  (all rotation matrices `1`; the tail formula holds with the trivial pair rotation).
* `constantCore_featureMap_eq`, `constantCore_exists_background`: in this frame the feature map is
  `(t, x₀, 1)` on the closed strip, and its jet background has compact range over the feature image.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## The constant strip and its identity frame -/

/-- The closed strip has unique derivatives. -/
theorem stationary_uniqueDiffOn_closedStrip : UniqueDiffOn ℝ Floer.closedStrip := by
  have heq : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp only [Floer.closedStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]
  rw [heq]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)

/-- The compactified strip parameter has dense range. -/
theorem stationary_denseRange_stripParameter : DenseRange stripParameter := by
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

/-- A strip that is not nonstationary is the constant strip over its input chord, on the whole
compactified square. -/
theorem stationary_map_eq_input {V E : Type} [Fintype E] (G : Graph V E)
    {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
    {i o : mixedStageChord G A s} (u : Strip A i o) (hu : ¬ u.Nonstationary) (q : Square) :
    u.map q = i.val q.2 := by
  obtain ⟨r, t⟩ := q
  have hEq : (fun x : ChordInterval ↦ u.map (x, t)) = fun _ ↦ i.val t := by
    apply stationary_denseRange_stripParameter.equalizer
      (u.map.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
    funext x
    have h := u.stripMap_eq_chord_of_not_nonstationary hu false (x, (t : ℝ))
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem _ t.property
    change u.map (stripParameter x, chordParameter (t : ℝ)) = i.val (chordParameter (t : ℝ)) at h
    simpa only [ht, Function.comp_apply, id_eq] using h
  exact congrFun hEq r

/-- The straightened compatible core of a stationary strip of a datum with the height Hamiltonian
is the constant start point of its input chord. -/
theorem stationary_straightened_eq {V E : Type} [Fintype E] (G : Graph V E) (a : Dart E → Vec3)
    {A : StripData (sphereProductForm (Dart E))}
    (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian) {s : Finset E}
    {i o : mixedStageChord G A s} (u : Strip A i o) (hu : ¬ u.Nonstationary) (q : Square) :
    (MixedStageCompatibleCoreMap.ofStrip G u).straightened a q = i.val chordStart := by
  rw [MixedStageCompatibleCoreMap.straightened_apply]
  change chordFlow (mixedStageRoundData a) (q.2 : ℝ) 0 (u.map q) = _
  rw [stationary_map_eq_input G u hu q,
    ← chord_eq_flow A (SmoothTwoForm.IsSymplectic.isNondegenerate
      (sphereProductForm_isSymplectic (Dart E))) i q.2,
    mixedStageCompatibleCore_chordFlow_eq a hH,
    chordFlow_trans _ (SmoothTwoForm.IsSymplectic.isNondegenerate
      (sphereProductForm_isSymplectic (Dart E))), chordFlow_self]

/-- The identity rotation transport of a constant compactified product map. -/
def constantStripProductTransport {D : Type} [Fintype D] {w : C(Square, D → UnitSphere)}
    {x : D → UnitSphere} (hw : ∀ q, w q = x) : StripProductTransport w where
  coords d :=
    { matrix := ContinuousMap.const _ 1
      orthogonal := fun _ ↦ (Matrix.specialOrthogonalGroup (Fin 3) ℝ).one_mem
      transport := fun q ↦ by
        change Matrix.mulVec (1 : M₃) (ofLp (w _ d : Vec3)) = ofLp (w q d : Vec3)
        rw [Matrix.one_mulVec, hw, hw]
      smooth := contDiffOn_const
      tailFormula := fun positive ↦ ⟨0, x d, 1, 1 / 2, by cases positive <;> norm_num,
        fun q _ ↦ by
          change (1 : M₃) = sphereTransportMatrix
              (fun j ↦ ofLp (w (q.1, chordIntervalLerp stripTransportMidpoint
                (sphereTransportSubdivision 0 j) q.2) d : Vec3)) (0 + 1) *
            (spherePairRotationMatrix (ofLp (x d : Vec3))
              (ofLp (w (q.1, stripTransportMidpoint) d : Vec3)) * 1)
          simp only [hw]
          rw [sphereTransportMatrix_eq_one_of_eq_const _ _ (unitSphere_dotProduct_self (x d))
              (fun _ _ ↦ rfl),
            spherePairRotationMatrix_self (unitSphere_dotProduct_self (x d)), one_mul, one_mul]⟩ }

theorem constantStripProductTransport_matrixMap {D : Type} [Fintype D]
    {w : C(Square, D → UnitSphere)} {x : D → UnitSphere} (hw : ∀ q, w q = x) (q : Square) :
    (constantStripProductTransport hw).matrixMap q = 1 := by
  rfl

/-! ## The jet background of a constant core in the identity frame -/

/-- On the closed strip the feature map of a constant core in the identity frame is
`(t, x₀, 1)`. -/
theorem constantCore_featureMap_eq {V E : Type} [Fintype E] {G : Graph V E} (a : Dart E → Vec3)
    {s : Finset E} (m : MixedStageCompatibleCoreMap G s) {x₀ : Dart E → UnitSphere}
    (hm : ∀ q, m.straightened a q = x₀) {z : Point} (hz : z ∈ Floer.closedStrip) :
    mixedStageCompatibleCoreSpatialFeatureMap G a m (constantStripProductTransport hm) z =
      (z.2, ((fun d ↦ ofLp (x₀ d : Vec3)), 1)) := by
  have ht : (chordParameter z.2 : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  change ((chordParameter z.2 : ℝ),
    (fun d ↦ ofLp (m.straightened a (stripParameter z.1, chordParameter z.2) d : Vec3)),
    (constantStripProductTransport hm).matrixMap (stripParameter z.1, chordParameter z.2)) = _
  rw [ht, hm, constantStripProductTransport_matrixMap]

/-- The jet background of a constant core in the identity frame, with compact range over the
feature image. -/
theorem constantCore_exists_background {V E : Type} [Fintype E] {G : Graph V E}
    (a : Dart E → Vec3) {s : Finset E} (m : MixedStageCompatibleCoreMap G s)
    {x₀ : Dart E → UnitSphere} (hm : ∀ q, m.straightened a q = x₀) :
    ∃ bg : Point →ᵇ RoundGraphSpatialJetFeatures E,
      (∀ w ∈ Floer.closedStrip,
        bg w = mixedStageCompatibleCoreSpatialJetAt G a m (constantStripProductTransport hm) w) ∧
      closure (range bg) ⊆
        Prod.fst ⁻¹' range (mixedStageCompatibleCoreSpatialFeatures G a m
          (constantStripProductTransport hm)) := by
  let T₀ := constantStripProductTransport hm
  let L : Point →L[ℝ] RoundGraphSpatialFeature E :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
  have hL (z : Point) (hz : z ∈ Floer.closedStrip) :
      HasFDerivWithinAt (stripMap (mixedStageCompatibleCoreSpatialFeatures G a m T₀)) L
        Floer.closedStrip z := by
    have h₀ : HasFDerivAt (fun w : Point ↦
        ((w.2, ((fun d ↦ ofLp (x₀ d : Vec3)), 1)) : RoundGraphSpatialFeature E)) L z :=
      hasFDerivAt_snd.prodMk (hasFDerivAt_const _ z)
    exact h₀.hasFDerivWithinAt.congr (fun w hw ↦ constantCore_featureMap_eq a m hm hw)
      (constantCore_featureMap_eq a m hm hz)
  have hD : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap (mixedStageCompatibleCoreSpatialFeatures G a m T₀))
        Floer.closedStrip z‖ ≤ ‖L‖ := fun z hz ↦ by
    rw [(hL z hz).fderivWithin (stationary_uniqueDiffOn_closedStrip z hz)]
  obtain ⟨bg, hbg, hrange⟩ := exists_stripJetFeatureBackground
    (mixedStageCompatibleCoreSpatialFeatures G a m T₀)
    ((contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G a m T₀).of_le (by simp)) hD
  exact ⟨bg, hbg, hrange⟩

end JainFirst.Unconditional.StageRegularity
