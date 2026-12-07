module

public import JainFirst.Unconditional.DiscClassSurgery.Uniform
public import JainFirst.Unconditional.DiscFaceIndex.ClassIndexTwo

/-!
# Audit of the disc-face class surgery (Agent C, lane `disc_face_index/smoothing`)

* Enforced axiom guards (`#guard_msgs`) for EVERY public declaration (theorems and definitions) of
  `Controls.lean`, `General.lean`, `Ordinary.lean`, `Trine.lean` and `Uniform.lean` in
  `JainFirst/Unconditional/DiscClassSurgery/`: only `propext`, `Classical.choice`, `Quot.sound`
  (48 guards).
* Interface checks (`example`s, no new public statement): the conclusion of the ordinary-stage
  sequence theorems (C3) is literally the class hypothesis of
  `selectedSection_index_eq_two_of_lowerClass` / `_upperClass`
  (`DiscFaceIndex/ClassIndexTwo.lean`), so for `s ≠ ∅` it yields eventually retained full index two;
  the neighbourhood forms feed the same theorems for every strip close to a preglue.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ENNReal Topology

namespace JainFirst.Unconditional.DiscClassSurgery

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeDiscFacePreglue JainFirst.Pairwise
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.DiscFaceIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

/-! ## Axiom guards -/

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.stripParameter_strictMono_surgery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.stripParameter_strictMono_surgery

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.chordInterval_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.chordInterval_trichotomy

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.sideTime_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.sideTime_mem_Icc

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.sideEndpoint_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.sideEndpoint_val

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.dist_sideEndpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.dist_sideEndpoint

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.abs_sideCoordinate_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.abs_sideCoordinate_im

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.abs_rescaledPoint_snd_sub_sideTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.abs_rescaledPoint_snd_sub_sideTime

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.equivRealProd_boundaryAffine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.equivRealProd_boundaryAffine

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.complexMap_comp_boundaryAffine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.complexMap_comp_boundaryAffine

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.eventually_mul_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.eventually_mul_lt

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.unitRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.unitRotation

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.rotatedDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.rotatedDisc

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.rotatedDisc_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.rotatedDisc_apply

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.rotatedDisc_eq_reparametrize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.rotatedDisc_eq_reparametrize

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.rotatedDisc_relClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.rotatedDisc_relClass

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.rotatedDisc_isHolomorphic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.rotatedDisc_isHolomorphic

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.rotatedDisc_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.rotatedDisc_one

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.exists_chordFlow_side_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.exists_chordFlow_side_close

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.tendstoLocallyUniformlyOn_rescaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.tendstoLocallyUniformlyOn_rescaled

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.chordStationaryStrip_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.chordStationaryStrip_node

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.eventually_dist_chord_lt_of_away' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.eventually_dist_chord_lt_of_away

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.sideExterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.sideExterior

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.nativeLowerDiscExterior_subset_sideExterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.nativeLowerDiscExterior_subset_sideExterior

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.nativeUpperDiscExterior_subset_sideExterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.nativeUpperDiscExterior_subset_sideExterior

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.le_norm_sideCoordinate_of_mem_sideExterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.le_norm_sideCoordinate_of_mem_sideExterior

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.exists_neck_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.exists_neck_control

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.exists_uniform_of_sequential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.exists_uniform_of_sequential

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.eventually_lowerDisc_class_of_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.eventually_lowerDisc_class_of_close

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.eventually_upperDisc_class_of_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.eventually_upperDisc_class_of_close

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.exists_lowerDisc_class_nhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.exists_lowerDisc_class_nhd

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.exists_upperDisc_class_nhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.exists_upperDisc_class_nhd

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.eventually_ordinaryLowerSmoothing_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.eventually_ordinaryLowerSmoothing_class

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.eventually_ordinaryUpperSmoothing_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.eventually_ordinaryUpperSmoothing_class

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.exists_ordinaryLowerSmoothing_class_nhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.exists_ordinaryLowerSmoothing_class_nhd

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.exists_ordinaryUpperSmoothing_class_nhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.exists_ordinaryUpperSmoothing_class_nhd

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.eventually_trineSmoothing_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.eventually_trineSmoothing_class

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.eventually_trineSmoothing_closedClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.eventually_trineSmoothing_closedClass

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.exists_trineSmoothing_class_nhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.exists_trineSmoothing_class_nhd

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.exists_trineSmoothing_closedClass_nhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.exists_trineSmoothing_closedClass_nhd

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.compactifiedMap_lengthShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.compactifiedMap_lengthShift

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.polygonClass_longitudinalShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.polygonClass_longitudinalShift

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.dist_longitudinalShift_compactifiedMap_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.dist_longitudinalShift_compactifiedMap_lt

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.exists_lowerDisc_class_nhd_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.exists_lowerDisc_class_nhd_uniform

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.exists_upperDisc_class_nhd_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.exists_upperDisc_class_nhd_uniform

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.exists_ordinaryLowerSmoothing_class_nhd_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.exists_ordinaryLowerSmoothing_class_nhd_uniform

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.exists_ordinaryUpperSmoothing_class_nhd_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.exists_ordinaryUpperSmoothing_class_nhd_uniform

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.exists_trineSmoothing_class_nhd_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.exists_trineSmoothing_class_nhd_uniform

/-- info: 'JainFirst.Unconditional.DiscClassSurgery.exists_trineSmoothing_closedClass_nhd_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscClassSurgery.exists_trineSmoothing_closedClass_nhd_uniform

/-! ## Interface checks against `DiscFaceIndex/ClassIndexTwo.lean` -/

local instance auditExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Lower face, `s ≠ ∅`: strips approaching the ordinary preglue eventually have index two. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3) {εL : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : JainFirst.Analysis.HilbertParameters)
    (P : OrdinaryStageFamily G φ axes F aL) (δ : ℝ) (hw : StageWeight G φ P δ) (s : Finset E)
    (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s) (a : LowerFaceFibre G φ z) (node : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (g : ℕ → Strip (P.data s) z z)
    (hclose : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ p : ChordInterval × ChordInterval,
      dist ((g n).map p)
        (ordinaryPreglue (G := G) (φ := φ) (P := P) (s := s) (x := z) (upper := false)
          a node (hε n) p) < η) :
    ∀ᶠ n in atTop, (fderiv ℝ (selectedSection G φ P hw hs (g n)).chart.sectionMap 0).index = 2 := by
  filter_upwards [eventually_ordinaryLowerSmoothing_class G φ P s z a node ε hε hε₀ g hclose]
    with n hn
  exact selectedSection_index_eq_two_of_lowerClass G φ axes F aL P δ hw s hs z a (g n) hn

/-- Upper face, `s ≠ ∅`: the same. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3) {εL : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : JainFirst.Analysis.HilbertParameters)
    (P : OrdinaryStageFamily G φ axes F aL) (δ : ℝ) (hw : StageWeight G φ P δ) (s : Finset E)
    (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s) (a : UpperFaceFibre G φ z) (node : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (g : ℕ → Strip (P.data s) z z)
    (hclose : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ p : ChordInterval × ChordInterval,
      dist ((g n).map p)
        (ordinaryPreglue (G := G) (φ := φ) (P := P) (s := s) (x := z) (upper := true)
          a node (hε n) p) < η) :
    ∀ᶠ n in atTop, (fderiv ℝ (selectedSection G φ P hw hs (g n)).chart.sectionMap 0).index = 2 := by
  filter_upwards [eventually_ordinaryUpperSmoothing_class G φ P s z a node ε hε hε₀ g hclose]
    with n hn
  exact selectedSection_index_eq_two_of_upperClass G φ axes F aL P δ hw s hs z a (g n) hn

/-- Lower face, `s ≠ ∅`, uniform form: for every node, every strip close to the preglue at a small
scale has index two. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3) {εL : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : JainFirst.Analysis.HilbertParameters)
    (P : OrdinaryStageFamily G φ axes F aL) (δ : ℝ) (hw : StageWeight G φ P δ) (s : Finset E)
    (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s) (a : LowerFaceFibre G φ z) :
    ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (node ε : ℝ) (hε : 0 < ε), ε < ε₁ →
      ∀ g : Strip (P.data s) z z,
      (∀ p : ChordInterval × ChordInterval, dist (g.map p)
        (ordinaryPreglue (G := G) (φ := φ) (P := P) (s := s) (x := z) (upper := false)
          a node hε p) < r) →
      (fderiv ℝ (selectedSection G φ P hw hs g).chart.sectionMap 0).index = 2 := by
  obtain ⟨ε₁, hε₁, r, hr, H⟩ := exists_ordinaryLowerSmoothing_class_nhd_uniform G φ P s z a
  exact ⟨ε₁, hε₁, r, hr, fun node ε hε hεlt g hg ↦
    selectedSection_index_eq_two_of_lowerClass G φ axes F aL P δ hw s hs z a g
      (H node ε hε hεlt g hg)⟩

end JainFirst.Unconditional.DiscClassSurgery
