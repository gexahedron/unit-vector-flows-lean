module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessSelectedConsumer
public import JainFirst.Pairwise.NativeOrdinaryCoherentCollar
public import JainFirst.Unconditional.Gluing.M1Reduction
import all JainFirst.Pairwise.NativeOrdinaryCoherentCollar

/-! Ordinary sequence coverage in the image of the existing punctured
collar, in the original translation quotient. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinarySliceCoverage

open Floer Floer.V4 NativeInterface.V2 Unconditional.OrdinaryStage
open Unconditional.SelectedWeight Unconditional.StageGluing.Frames
open Unconditional.StageGluing.Frames.NeckContinuity Unconditional.Gluing
open NativeOrdinaryPhysicalPhaseSlices NativeOrdinaryTwistedSpliceSource
open NativeBaseStage
open Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)
open Unconditional.StageCoherentCorrections (StageCoherentCorrectionFamily)

open JainFirst.Analysis.NativeCoherentBrokenCollar

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance {E : Type} [Fintype E] : IsManifold (sphereProductModel (Dart E)) ∞
    (Dart E → UnitSphere) := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : Dart E, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi
    (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
  {δ : ℝ} {hw : StageWeight G φ P δ}
  {S : AllStageTwistedSourceThreshold G φ hw} {C : AllStagePhysicalPhaseSlices G φ hw S}
  (K : StageCoherentCorrectionFamily S C) (L : NativeOrdinaryCoherentCollar.CollarFamily K.family)
  (b : AllStageBrokenConfigurations G φ P)

local notation "D" => P.data b.stage

/-- Sufficiently late points of a sequence converging to the ordinary
broken pair hit the original chart, with arbitrarily long necks. -/
theorem eventually_stage_chart_of_moduliBrokenConverges
    {rate : ℝ} (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (s : ℕ → StripModuli b.input b.output)
    (hs : ModuliBrokenConverges D s b.left.val b.right.val) (R₁ : ℝ) :
    ∀ᶠ m in atTop, ∃ t : Ioo (0 : ℝ) (1 / L.neck),
      R₁ < (reciprocalNeckHomeomorph L.neck_pos t).val ∧ (L.chart b t).val = s m := by
  obtain ⟨N, hN, hCover⟩ := exists_stage_nativeStripCover_on_original_packet K b hPacket
  obtain ⟨w, hw, hBroken⟩ := hs
  filter_upwards [hCover (fun m ↦ (w m).val) hBroken (max R₁ L.neck)] with m hm
  obtain ⟨R, hR, hRmax, a, hMap⟩ := hm
  have hR₁ : R₁ < R := (le_max_left _ _).trans_lt hRmax
  have hRL : L.neck < R := (le_max_right _ _).trans_lt hRmax
  let e := reciprocalNeckHomeomorph L.neck_pos
  let t := e.symm ⟨R, hRL⟩
  have he : e t = ⟨R, hRL⟩ := e.apply_symm_apply _
  refine ⟨t, ?_, ?_⟩
  · change R₁ < (e t).val
    rw [he]
    exact hR₁
  · rw [L.chart_eq_stripPoint b t, ← hw m]
    unfold NativeInterface.V2.stripPoint
    apply Quotient.sound
    apply stripTranslation_of_eqOn_shift D (a := a)
    intro z hz
    have hMap' (r : Ioi L.neck) (hr : r.val = R) :
        stripMap (K.family.nativeStrip b r.val (L.threshold_le.trans r.property.le)).map z =
          stripMap (w m).val.map (z + (a, 0)) := by
      cases r with
      | mk r hrr =>
        dsimp only at hr
        subst r
        exact hMap z hz
    exact hMap' (e t) (congrArg Subtype.val he)

end JainFirst.Pairwise.NativeOrdinarySliceCoverage

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceCoverage.eventually_stage_chart_of_moduliBrokenConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceCoverage.eventually_stage_chart_of_moduliBrokenConverges
