module

public import JainFirst.Unconditional.StageGluing.Frames.Interfaces
public import JainFirst.Unconditional.StageGluing.Frames.Transport.Derivative
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Floer.V4.PairExistence.StripProductTransport

/-!
# The splice for the literal preglue

* The true jet of a core in a transport, read through its two derivative slots
  (`norm_jetAt_le`, `norm_fderivWithin_raw_le_jet`, `norm_fderivWithin_matrix_le_jet`).
* Per dart: the fixed data (`spliceFixedAt`, from the end chords of the two strips and the stage
  Hamiltonian) and the neck data (`spliceDataAt`, from `FullPhysicalPreglue`, every stage).
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames.Transport

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage
open JainFirst.Native.BlockG2 (lengthShift lengthShift_start lengthShift_finish
  lengthShift_stripParameter)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local notation "S₀" => Floer.closedStrip
local notation "Q" => ChordInterval × ChordInterval

/-! ## Reading the true jet -/

/-- A continuous linear map on the plane is bounded by its values on the basis. -/
theorem norm_le_basis {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (L : ℝ × ℝ →L[ℝ] X) :
    ‖L‖ ≤ ‖L (1, 0)‖ + ‖L (0, 1)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hw, map_add, map_smul, map_smul]
  have h1 : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
  have h2 : ‖w.2‖ ≤ ‖w‖ := norm_snd_le w
  calc ‖w.1 • L (1, 0) + w.2 • L (0, 1)‖ ≤ ‖w.1‖ * ‖L (1, 0)‖ + ‖w.2‖ * ‖L (0, 1)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) (norm_smul_le _ _))
    _ ≤ ‖w‖ * ‖L (1, 0)‖ + ‖w‖ * ‖L (0, 1)‖ := by gcongr
    _ = _ := by
        have : ‖(w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)))‖ = ‖w‖ := by rw [← hw]
        rw [this]; ring

theorem norm_snd_fst_le {A B C : Type} [SeminormedAddCommGroup A] [SeminormedAddCommGroup B]
    [SeminormedAddCommGroup C] (x : A × B × C) : ‖x.2.1‖ ≤ ‖x‖ :=
  (norm_fst_le x.2).trans (norm_snd_le x)

theorem norm_snd_snd_le {A B C : Type} [SeminormedAddCommGroup A] [SeminormedAddCommGroup B]
    [SeminormedAddCommGroup C] (x : A × B × C) : ‖x.2.2‖ ≤ ‖x‖ :=
  (norm_snd_le x.2).trans (norm_snd_le x)

section Jet

variable {V E : Type} [Fintype E] (G : Graph V E) (a : Dart E → Vec3) {s : Finset E}
  (m : MixedStageCompatibleCoreMap G s) (T : StripProductTransport (m.straightened a))

/-- The raw straightened position. -/
def rawMap : ℝ × ℝ → (Dart E → Fin 3 → ℝ) :=
  fun w d ↦ WithLp.ofLp (stripMap (m.straightened a) w d : Vec3)

theorem contDiffOn_rawMap : ContDiffOn ℝ ∞ (rawMap G a m) S₀ := by
  apply contDiffOn_pi.2
  intro d
  exact ((contMDiff_unitSphere_raw.comp (contMDiff_apply (i := d))).comp_contMDiffOn
    (m.straightened_smooth a)).contDiffOn

theorem fderivWithin_featureMap {z : ℝ × ℝ} (hz : z ∈ S₀) :
    fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) S₀ z =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((fderivWithin ℝ (rawMap G a m) S₀ z).prod
        (fderivWithin ℝ (stripMap T.matrixMap) S₀ z)) := by
  have hR : ContDiffOn ℝ ∞ (rawMap G a m) S₀ := contDiffOn_rawMap G a m
  have hJ : ContDiffOn ℝ ∞ (stripMap T.matrixMap) S₀ := T.matrixMap_smooth
  have hEq : EqOn (mixedStageCompatibleCoreSpatialFeatureMap G a m T)
      (fun z : ℝ × ℝ ↦ (z.2, rawMap G a m z, stripMap T.matrixMap z)) S₀ := fun z hz ↦
    Prod.ext (mixedStageCompatibleCoreSpatialFeatureMap_time G a m T hz) rfl
  rw [fderivWithin_congr' hEq hz]
  exact (hasFDerivAt_snd.hasFDerivWithinAt.prodMk
    (((hR.differentiableOn (by simp)) z hz).hasFDerivWithinAt.prodMk
      ((hJ.differentiableOn (by simp)) z hz).hasFDerivWithinAt)).fderivWithin
        (uniqueDiffOn_closedStrip' z hz)

theorem norm_rawMap_le (z : ℝ × ℝ) : ‖rawMap G a m z‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ norm_rawPt_le_one _

theorem norm_stripMap_matrixMap_le (z : ℝ × ℝ) : ‖stripMap T.matrixMap z‖ ≤ 3 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun d ↦ norm_le_three_of_mem ((T.coords d).orthogonal _)

/-- The true jet is bounded by its two derivative slots. -/
theorem norm_jetAt_le {z : ℝ × ℝ} (hz : z ∈ S₀) :
    ‖mixedStageCompatibleCoreSpatialJetAt G a m T z‖ ≤
      3 + ‖fderivWithin ℝ (rawMap G a m) S₀ z‖ + ‖fderivWithin ℝ (stripMap T.matrixMap) S₀ z‖ := by
  have hD := fderivWithin_featureMap G a m T hz
  have hval : mixedStageCompatibleCoreSpatialFeatureMap G a m T z =
      (z.2, rawMap G a m z, stripMap T.matrixMap z) :=
    Prod.ext (mixedStageCompatibleCoreSpatialFeatureMap_time G a m T hz) rfl
  have hz2 : ‖z.2‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hz.1], hz.2⟩
  have hA := norm_nonneg (fderivWithin ℝ (rawMap G a m) S₀ z)
  have hB := norm_nonneg (fderivWithin ℝ (stripMap T.matrixMap) S₀ z)
  have hL : ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((fderivWithin ℝ (rawMap G a m) S₀ z).prod
      (fderivWithin ℝ (stripMap T.matrixMap) S₀ z))‖ ≤
        1 + ‖fderivWithin ℝ (rawMap G a m) S₀ z‖ +
          ‖fderivWithin ℝ (stripMap T.matrixMap) S₀ z‖ := by
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, ContinuousLinearMap.opNorm_prod,
      Prod.norm_def]
    have := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hv : ‖mixedStageCompatibleCoreSpatialFeatureMap G a m T z‖ ≤ 3 := by
    rw [hval]
    exact norm_prod_le_iff.2 ⟨hz2.trans (by norm_num), norm_prod_le_iff.2
      ⟨(norm_rawMap_le G a m z).trans (by norm_num), norm_stripMap_matrixMap_le G a m T z⟩⟩
  have happ (w : ℝ × ℝ) (hw : ‖w‖ ≤ 1) :
      ‖fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) S₀ z w‖ ≤
        1 + ‖fderivWithin ℝ (rawMap G a m) S₀ z‖ + ‖fderivWithin ℝ (stripMap T.matrixMap) S₀ z‖ := by
    rw [hD]
    exact (ContinuousLinearMap.le_of_opNorm_le _ hL w).trans
      (mul_le_of_le_one_right (by positivity) hw)
  have h10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have h01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  change ‖(mixedStageCompatibleCoreSpatialFeatureMap G a m T z,
    (fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) S₀ z (1, 0),
      fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) S₀ z (0, 1)))‖ ≤ _
  exact norm_prod_le_iff.2 ⟨hv.trans (by linarith), norm_prod_le_iff.2
    ⟨(happ _ h10).trans (by linarith), (happ _ h01).trans (by linarith)⟩⟩

theorem norm_jet_slot₁ (z : ℝ × ℝ) :
    ‖fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) S₀ z (1, 0)‖ ≤
      ‖mixedStageCompatibleCoreSpatialJetAt G a m T z‖ := by
  have h : mixedStageCompatibleCoreSpatialJetAt G a m T z =
      (mixedStageCompatibleCoreSpatialFeatureMap G a m T z,
        (fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) S₀ z (1, 0),
          fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) S₀ z (0, 1))) := rfl
  rw [h]
  exact norm_snd_fst_le (mixedStageCompatibleCoreSpatialFeatureMap G a m T z,
    (fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) S₀ z (1, 0),
      fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) S₀ z (0, 1)))

theorem norm_jet_slot₂ (z : ℝ × ℝ) :
    ‖fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) S₀ z (0, 1)‖ ≤
      ‖mixedStageCompatibleCoreSpatialJetAt G a m T z‖ := by
  have h : mixedStageCompatibleCoreSpatialJetAt G a m T z =
      (mixedStageCompatibleCoreSpatialFeatureMap G a m T z,
        (fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) S₀ z (1, 0),
          fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) S₀ z (0, 1))) := rfl
  rw [h]
  exact norm_snd_snd_le (mixedStageCompatibleCoreSpatialFeatureMap G a m T z,
    (fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) S₀ z (1, 0),
      fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) S₀ z (0, 1)))

/-- The position slot of the jet bounds the derivative of the raw position. -/
theorem norm_fderivWithin_raw_le_jet {z : ℝ × ℝ} (hz : z ∈ S₀) :
    ‖fderivWithin ℝ (rawMap G a m) S₀ z‖ ≤ 2 * ‖mixedStageCompatibleCoreSpatialJetAt G a m T z‖ := by
  have hD := fderivWithin_featureMap G a m T hz
  have hslot (w : ℝ × ℝ) : fderivWithin ℝ (rawMap G a m) S₀ z w =
      (fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) S₀ z w).2.1 := by
    rw [hD]; rfl
  have h1 : ‖fderivWithin ℝ (rawMap G a m) S₀ z (1, 0)‖ ≤
      ‖mixedStageCompatibleCoreSpatialJetAt G a m T z‖ := by
    rw [hslot]
    exact ((norm_fst_le _).trans (norm_snd_le _)).trans (norm_jet_slot₁ G a m T z)
  have h2 : ‖fderivWithin ℝ (rawMap G a m) S₀ z (0, 1)‖ ≤
      ‖mixedStageCompatibleCoreSpatialJetAt G a m T z‖ := by
    rw [hslot]
    exact ((norm_fst_le _).trans (norm_snd_le _)).trans (norm_jet_slot₂ G a m T z)
  exact (norm_le_basis _).trans (by linarith)

/-- The frame slot of the jet bounds the derivative of the frame matrices. -/
theorem norm_fderivWithin_matrix_le_jet {z : ℝ × ℝ} (hz : z ∈ S₀) :
    ‖fderivWithin ℝ (stripMap T.matrixMap) S₀ z‖ ≤
      2 * ‖mixedStageCompatibleCoreSpatialJetAt G a m T z‖ := by
  have hD := fderivWithin_featureMap G a m T hz
  have hslot (w : ℝ × ℝ) : fderivWithin ℝ (stripMap T.matrixMap) S₀ z w =
      (fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) S₀ z w).2.2 := by
    rw [hD]; rfl
  have h1 : ‖fderivWithin ℝ (stripMap T.matrixMap) S₀ z (1, 0)‖ ≤
      ‖mixedStageCompatibleCoreSpatialJetAt G a m T z‖ := by
    rw [hslot]
    exact ((norm_snd_le _).trans (norm_snd_le _)).trans (norm_jet_slot₁ G a m T z)
  have h2 : ‖fderivWithin ℝ (stripMap T.matrixMap) S₀ z (0, 1)‖ ≤
      ‖mixedStageCompatibleCoreSpatialJetAt G a m T z‖ := by
    rw [hslot]
    exact ((norm_snd_le _).trans (norm_snd_le _)).trans (norm_jet_slot₂ G a m T z)
  exact (norm_le_basis _).trans (by linarith)

end Jet

/-! ## Per-dart data of the literal preglue -/

section Data

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
  {input middle output : mixedStageChord G A s}
  (u : Strip A middle output) (v : Strip A input middle) (a : Dart E → Vec3)

/-- The fixed unit vector orthogonal to the middle-chord point. -/
def orthoVec (c : UnitSphere) : Fin 3 → ℝ :=
  Classical.choose (exists_unit_orthogonal (rawPt_dotProduct_self c))

theorem orthoVec_spec (c : UnitSphere) :
    orthoVec c ⬝ᵥ orthoVec c = 1 ∧ rawPt c ⬝ᵥ orthoVec c = 0 :=
  Classical.choose_spec (exists_unit_orthogonal (rawPt_dotProduct_self c))

theorem straightened_finish (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian)
    (t : ChordInterval) :
    (MixedStageCompatibleCoreMap.ofStrip G u).straightened a (chordFinish, t) =
      middle.val chordStart := by
  rw [MixedStageCompatibleCoreMap.straightened_apply]
  change chordFlow (mixedStageRoundData a) (t : ℝ) 0 (u.map (chordFinish, t)) = _
  rw [← mixedStageCompatibleCore_chordFlow_eq a hH, u.atInput,
    ← chord_eq_flow A ((sphereProductForm_isSymplectic (Dart E)).isNondegenerate) middle t,
    chordFlow_trans A ((sphereProductForm_isSymplectic (Dart E)).isNondegenerate), chordFlow_self]

theorem straightened_start (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian)
    (t : ChordInterval) :
    (MixedStageCompatibleCoreMap.ofStrip G v).straightened a (chordStart, t) =
      middle.val chordStart := by
  rw [MixedStageCompatibleCoreMap.straightened_apply]
  change chordFlow (mixedStageRoundData a) (t : ℝ) 0 (v.map (chordStart, t)) = _
  rw [← mixedStageCompatibleCore_chordFlow_eq a hH, v.atOutput,
    ← chord_eq_flow A ((sphereProductForm_isSymplectic (Dart E)).isNondegenerate) middle t,
    chordFlow_trans A ((sphereProductForm_isSymplectic (Dart E)).isNondegenerate), chordFlow_self]

/-- The fixed data of the splice at one dart. -/
theorem spliceFixedAt (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian)
    (Tu : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a))
    (Tv : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a))
    (d : Dart E) :
    SpliceFixed (Tu.coords d) (Tv.coords d) (middle.val chordStart d)
      (orthoVec (middle.val chordStart d)) where
  uEnd t := congrFun (straightened_finish G u a hH t) d
  vEnd t := congrFun (straightened_start G v a hH t) d
  f_unit := (orthoVec_spec _).1
  cf := (orthoVec_spec _).2

variable {u v} {R : ℝ} {m : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}

theorem preglue_column_left (hm : FullPhysicalPreglue G u v R m) {q : Q}
    (hq : (q.1 : ℝ) ≤ stripParameter (-1)) :
    (FullPhysicalPreglue.core G hm).straightened a q =
      (MixedStageCompatibleCoreMap.ofStrip G u).straightened a (lengthShift R q.1, q.2) := by
  rw [MixedStageCompatibleCoreMap.straightened_apply, MixedStageCompatibleCoreMap.straightened_apply]
  change chordFlow (mixedStageRoundData a) (q.2 : ℝ) 0 (m q) =
    chordFlow (mixedStageRoundData a) (q.2 : ℝ) 0 (u.map (lengthShift R q.1, q.2))
  congr 1
  obtain ⟨x, t⟩ := q
  rcases chordInterval_cases x with rfl | rfl | ⟨s₁, rfl⟩
  · rw [lengthShift_start, hm.2.1, u.atOutput]
  · exact absurd hq (not_le.2 (stripParameter_val_mem_Ioo (-1)).2)
  · have hs : s₁ ≤ -1 := stripParameter_val_le.1 hq
    have h := hm.2.2.2.2.2.1 (s₁, (t : ℝ)) t.property hs
    rw [show ((s₁, (t : ℝ)) + (R, 0) : ℝ × ℝ) = (s₁ + R, (t : ℝ)) by ext <;> simp,
      stripMap_param, stripMap_param] at h
    rw [h, lengthShift_stripParameter]

theorem preglue_column_right (hm : FullPhysicalPreglue G u v R m) {q : Q}
    (hq : (stripParameter 1 : ℝ) ≤ q.1) :
    (FullPhysicalPreglue.core G hm).straightened a q =
      (MixedStageCompatibleCoreMap.ofStrip G v).straightened a (lengthShift (-R) q.1, q.2) := by
  rw [MixedStageCompatibleCoreMap.straightened_apply, MixedStageCompatibleCoreMap.straightened_apply]
  change chordFlow (mixedStageRoundData a) (q.2 : ℝ) 0 (m q) =
    chordFlow (mixedStageRoundData a) (q.2 : ℝ) 0 (v.map (lengthShift (-R) q.1, q.2))
  congr 1
  obtain ⟨x, t⟩ := q
  rcases chordInterval_cases x with rfl | rfl | ⟨s₁, rfl⟩
  · exact absurd hq (not_le.2 (stripParameter_val_mem_Ioo 1).1)
  · rw [lengthShift_finish, hm.2.2.1, v.atInput]
  · have hs : 1 ≤ s₁ := stripParameter_val_le.1 hq
    have h := hm.2.2.2.2.2.2.1 (s₁, (t : ℝ)) t.property hs
    rw [show ((s₁, (t : ℝ)) - (R, 0) : ℝ × ℝ) = (s₁ + -R, (t : ℝ)) by ext <;> simp [sub_eq_add_neg],
      stripMap_param, stripMap_param] at h
    rw [h, lengthShift_stripParameter]

theorem spliceCoord_left (hm : FullPhysicalPreglue G u v R m) (d : Dart E) (q : Q)
    (hq : (q.1 : ℝ) ≤ stripParameter (-1)) :
    stripSphereCoordinate ((FullPhysicalPreglue.core G hm).straightened a) d q =
      stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a) d
        (lengthShift R q.1, q.2) :=
  congrFun (preglue_column_left G a hm hq) d

theorem spliceCoord_right (hm : FullPhysicalPreglue G u v R m) (d : Dart E) (q : Q)
    (hq : (stripParameter 1 : ℝ) ≤ q.1) :
    stripSphereCoordinate ((FullPhysicalPreglue.core G hm).straightened a) d q =
      stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a) d
        (lengthShift (-R) q.1, q.2) :=
  congrFun (preglue_column_right G a hm hq) d

theorem spliceCoord_smooth (hm : FullPhysicalPreglue G u v R m) (d : Dart E) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦
      rawPt (stripMap (stripSphereCoordinate ((FullPhysicalPreglue.core G hm).straightened a) d) z))
      Floer.closedStrip := by
  have h := contDiffOn_pi.1 (contDiffOn_rawMap G a (FullPhysicalPreglue.core G hm)) d
  exact h.congr fun z _ ↦ rfl

/-- The neck data of the splice at one dart. -/
def spliceDataAt (hm : FullPhysicalPreglue G u v R m) (d : Dart E) :
    SpliceData (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a) d)
      (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a) d) where
  U := stripSphereCoordinate ((FullPhysicalPreglue.core G hm).straightened a) d
  R := R
  left := spliceCoord_left G a hm d
  right := spliceCoord_right G a hm d
  smooth := spliceCoord_smooth G a hm d

end Data

end JainFirst.Unconditional.StageGluing.Frames.Transport
