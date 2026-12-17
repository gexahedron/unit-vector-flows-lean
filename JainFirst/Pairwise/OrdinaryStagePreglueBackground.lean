module

public import JainFirst.Pairwise.OrdinaryStagePreglueBase
public import JainFirst.Pairwise.OrdinaryStagePreglueSection
public import JainFirst.Unconditional.SelectedWeight.ConsumerFit
public import JainFirst.Floer.StripLongitudinalShift
import all JainFirst.Floer.StripLongitudinalShift
import all JainFirst.Floer.CompactStripShift
import all JainFirst.Floer.V4.PairExistence.ChordFlowStrip
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import all JainFirst.Pairwise.MixedStageCompatibleCoreMap

/-!
# Actual completed backgrounds at the selected-stage preglue

The original translated exterior strips provide the two quantitative
ends. A certified transport of the same preglue then gives a bounded
true-jet background. The completed coefficient section is constructed
from this background, without a section-existence assumption.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.OrdinaryStagePreglue

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "EndModel" => BoundaryCoordinates (Module.finrank ℝ (V → Fin 3 → ℝ))

variable {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
  {input middle output : mixedStageChord G A s}
  {u : Strip A middle output} {v : Strip A input middle} {R : ℝ}
  {m : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}

/-- The retained smooth preglue is itself the geometric core. -/
def FullPhysicalPreglue.core (hm : FullPhysicalPreglue G u v R m) :
    MixedStageCompatibleCoreMap G s :=
  ⟨m, hm.1, hm.2.2.2.1, hm.2.2.2.2.1⟩

omit [Fintype V] [DecidableEq E] in
private theorem straightened_eq_of_map_eq (axes : Dart E → Vec3)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (c : MixedStageCompatibleCoreMap G s)
    {i o : mixedStageChord G A s} (w : Strip A i o) (z : Point)
    (hz : stripMap c.map z = stripMap w.map z) :
    stripMap (c.straightened axes) z = stripMap (chordFlowStraightenedMap hω w) z := by
  change chordFlow (mixedStageRoundData axes) (chordParameter z.2 : ℝ) 0 (stripMap c.map z) =
    chordFlow A (chordParameter z.2 : ℝ) 0 (stripMap w.map z)
  rw [mixedStageCompatibleCore_chordFlow_eq axes hH, hz]

omit [Fintype V] [DecidableEq E] in
/-- The literal left exterior is the original translated and untwisted strip. -/
theorem preglue_straightened_left (axes : Dart E → Vec3)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hm : FullPhysicalPreglue G u v R m) {z : Point}
    (hz : z ∈ Floer.closedStrip) (hx : z.1 ≤ -1) :
    stripMap ((hm.core G).straightened axes) z =
      stripMap (chordFlowStraightenedMap hω (u.longitudinalShift R)) z := by
  apply straightened_eq_of_map_eq G axes hH
  rw [Strip.longitudinalShift_map, stripMap_compactStripShift]
  have hpoint : z + (R, 0) = (z.1 + R, z.2) := by ext <;> simp
  exact (hm.2.2.2.2.2.1 z hz hx).trans (congrArg (stripMap u.map) hpoint)

omit [Fintype V] [DecidableEq E] in
/-- The literal right exterior is the original translated and untwisted strip. -/
theorem preglue_straightened_right (axes : Dart E → Vec3)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hm : FullPhysicalPreglue G u v R m) {z : Point}
    (hz : z ∈ Floer.closedStrip) (hx : 1 ≤ z.1) :
    stripMap ((hm.core G).straightened axes) z =
      stripMap (chordFlowStraightenedMap hω (v.longitudinalShift (-R))) z := by
  apply straightened_eq_of_map_eq G axes hH
  rw [Strip.longitudinalShift_map, stripMap_compactStripShift]
  have hpoint : z - (R, 0) = (z.1 + -R, z.2) := by ext <;> simp [sub_eq_add_neg]
  exact (hm.2.2.2.2.2.2.1 z hz hx).trans (congrArg (stripMap v.map) hpoint)

variable {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL)

/-- Every literal preglue at a height stage has the actual full completed
coefficient section, with a true bounded background and no equation at zero
assumed. This construction may depend on the neck; its centre norm does not. -/
theorem exists_preglueCoefficientSection {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : HeightStage G s)
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    {R : ℝ} {m : C(Square, Pt)} (hm : FullPhysicalPreglue G u v R m) :
    ∃ T : StripProductTransport ((hm.core G).straightened axes),
      Nonempty (CoefficientSection G φ axes (hm.core G) T (P.data s) δ) := by
  let c := hm.core G
  let q := c.straightened axes
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified q (c.straightened_smooth axes)
  obtain ⟨⟨hi, ho⟩, _⟩ := hw.2.1 s hs input output
  obtain ⟨γi, hγi, hI⟩ := hi.2.2
  obtain ⟨γo, hγo, hO⟩ := ho.2.2
  let κ := (δ + min γi γo) / 2
  have hδκ : δ < κ := by
    dsimp only [κ]
    linarith [lt_min hγi hγo]
  have hκ : 0 < κ := hw.1.trans hδκ
  have hκmin : κ < min γi γo := by
    dsimp only [κ]
    linarith [lt_min hγi hγo]
  have hBand : (Set.prod (univ : Set ℝ) Width) = Floer.closedStrip := by
    ext z
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩
  have hEnd : ∀ positive : Bool, ∃ (a : Pt) (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, EndModel) Pt EndModel ∞),
      (∀ t, q (if positive = true then chordFinish else chordStart, t) = a) ∧
      a ∈ ψ.source ∧ ψ a = 0 ∧
      ∃ C > (0 : ℝ), ∀ᶠ x in (if positive = true then (atTop : Filter ℝ) else atBot),
        ∀ t ∈ Width, stripMap q (x, t) ∈ ψ.source ∧
          ‖ψ (stripMap q (x, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ stripMap q) Floer.closedStrip (x, t)‖ ≤
              C * Real.exp (-κ * |x|) := by
    intro positive
    cases positive
    · obtain ⟨ψ, hp, hp0, hTail⟩ := hO true
      obtain ⟨C, hC, hTail⟩ := hTail middle (u.longitudinalShift R) κ hκ
        (hκmin.trans_le (min_le_right _ _))
      have hMap : (chordFlowStraightenedStrip (sphereProductForm_isSymplectic D) (u.longitudinalShift R)).map =
          chordFlowStraightenedMap hω (u.longitudinalShift R) := rfl
      rw [hMap, hBand] at hTail
      refine ⟨output.val chordStart, ψ, ?_, hp, hp0, C, hC, ?_⟩
      · intro t
        change chordFlow (mixedStageRoundData axes) (t : ℝ) 0 (m (chordStart, t)) = _
        rw [← mixedStageCompatibleCore_chordFlow_eq axes (P.height s hs), hm.2.1,
          ← chord_eq_flow (P.data s) hω output t,
          chordFlow_trans (P.data s) hω, chordFlow_self]
      filter_upwards [hTail, eventually_lt_atBot (-1 : ℝ)] with x hx hX t ht
      have he : ψ ∘ stripMap q =ᶠ[𝓝[Floer.closedStrip] (x, t)]
          ψ ∘ stripMap (chordFlowStraightenedMap hω (u.longitudinalShift R)) := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds
            ((isOpen_lt continuous_fst continuous_const).mem_nhds
              (show (x, t) ∈ {z : Point | z.1 < -1} from hX))] with z hz hzx
        exact congrArg ψ (preglue_straightened_left G axes (P.height s hs) hm hz hzx.le)
      have hAt := preglue_straightened_left G axes (P.height s hs) hm (z := (x, t)) ht hX.le
      refine ⟨hAt.symm ▸ (hx t ht).1, ?_⟩
      have hvalue := he.self_of_nhdsWithin ht
      dsimp only [Function.comp_apply] at hvalue
      rw [hvalue, he.fderivWithin_eq_of_mem ht]
      exact (hx t ht).2
    · obtain ⟨ψ, hp, hp0, hTail⟩ := hI false
      obtain ⟨C, hC, hTail⟩ := hTail middle (v.longitudinalShift (-R)) κ hκ
        (hκmin.trans_le (min_le_left _ _))
      have hMap : (chordFlowStraightenedStrip (sphereProductForm_isSymplectic D) (v.longitudinalShift (-R))).map =
          chordFlowStraightenedMap hω (v.longitudinalShift (-R)) := rfl
      rw [hMap, hBand] at hTail
      refine ⟨input.val chordStart, ψ, ?_, hp, hp0, C, hC, ?_⟩
      · intro t
        change chordFlow (mixedStageRoundData axes) (t : ℝ) 0 (m (chordFinish, t)) = _
        rw [← mixedStageCompatibleCore_chordFlow_eq axes (P.height s hs), hm.2.2.1,
          ← chord_eq_flow (P.data s) hω input t,
          chordFlow_trans (P.data s) hω, chordFlow_self]
      filter_upwards [hTail, eventually_gt_atTop (1 : ℝ)] with x hx hX t ht
      have he : ψ ∘ stripMap q =ᶠ[𝓝[Floer.closedStrip] (x, t)]
          ψ ∘ stripMap (chordFlowStraightenedMap hω (v.longitudinalShift (-R))) := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds
            ((isOpen_lt continuous_const continuous_fst).mem_nhds
              (show (x, t) ∈ {z : Point | 1 < z.1} from hX))] with z hz hzx
        exact congrArg ψ (preglue_straightened_right G axes (P.height s hs) hm hz hzx.le)
      have hAt := preglue_straightened_right G axes (P.height s hs) hm (z := (x, t)) ht hX.le
      refine ⟨hAt.symm ▸ (hx t ht).1, ?_⟩
      have hvalue := he.self_of_nhdsWithin ht
      dsimp only [Function.comp_apply] at hvalue
      rw [hvalue, he.fderivWithin_eq_of_mem ht]
      exact (hx t ht).2
  obtain ⟨background, _, hCompact, hJet⟩ :=
    exists_mixedStageCompatibleCoreSpatialJetBackground_of_chart_tails G axes c T
      (U := univ) (subset_univ _) hCert hκ hEnd
  exact ⟨T, exists_coefficientSection_of_jetBackground G φ axes c T (P.data s) δ
    (P.height s hs) hw.1.le background hJet hCompact⟩

end JainFirst.Pairwise.OrdinaryStagePreglue
