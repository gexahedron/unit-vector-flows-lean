module

public import JainFirst.Pairwise.NativeTrineSliceClosenessConsumer
public import JainFirst.Pairwise.NativeTrineCoherentCollar
public import JainFirst.Unconditional.Gluing.M1Reduction
import all JainFirst.Pairwise.NativeTrineCoherentCollar
import all JainFirst.Unconditional.CollarValueUniqueness.Consumer

/-! Local-S cover in the image of the original punctured collar. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.Gluing JainFirst.Unconditional.TrineCoherentCorrections
open JainFirst.Unconditional.CollarValueUniqueness.Consumer
open JainFirst.Pairwise.NativeBaseStage

open JainFirst.Analysis.NativeCoherentBrokenCollar

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  {F : TrineKleinHilbertHeightFamily ε} {a : HilbertParameters}
  {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate}
  {hδ : 0 ≤ δ} {hδ' : 0 < δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  {C : TrineCoherentCorrectionFamily A hδ Csl}
  (K : NativeTrineCoherentCollar.CollarFamily C hδ')
  (b : TrineHeightBrokenConfigurations (F.data a))

local notation "D" => F.data a

/-- Sufficiently late local-S points are in the literal original chart,
and may be read at any prescribed lower bound on their necks. -/
theorem eventually_trine_chart_of_moduliBrokenConverges
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (s : ℕ → Floer.StripModuli b.1 b.2.1)
    (hs : ModuliBrokenConverges D s (A.branches b).left.representative
      (A.branches b).right.representative) (R₁ : ℝ) :
    ∀ᶠ m in atTop, ∃ t : Ioo (0 : ℝ) (1 / K.neck),
      R₁ < (reciprocalNeckHomeomorph K.neck_pos t).val ∧ (K.chart b t).val = s m := by
  obtain ⟨N, hN, hCover⟩ := exists_trine_stripCover_on_original_packet C b hPacket
  obtain ⟨w, hw, hBroken⟩ := hs
  filter_upwards [hCover (fun m ↦ (w m).val) hBroken (max R₁ K.neck)] with m hm
  obtain ⟨R, hR, hRmax, a', hMap⟩ := hm
  have hR₁ : R₁ < R := (le_max_left _ _).trans_lt hRmax
  have hRK : K.neck < R := (le_max_right _ _).trans_lt hRmax
  let e := reciprocalNeckHomeomorph K.neck_pos
  let t := e.symm ⟨R, hRK⟩
  have he : e t = ⟨R, hRK⟩ := e.apply_symm_apply _
  refine ⟨t, ?_, ?_⟩
  · change R₁ < (e t).val
    rw [he]
    exact hR₁
  · rw [K.chart_eq_stripPoint b t, ← hw m]
    unfold NativeInterface.V2.stripPoint
    apply Quotient.sound
    apply stripTranslation_of_eqOn_shift D (a := a')
    intro z hz
    let eval (r : Ici C.neck) :=
      (originalPacket A b r.val (C.original_neck_le.trans r.property)).tube.map
        (C.correction b r.val r.property)
    have hneck : (⟨(e t).val, K.original_neck_le.trans (e t).property.le⟩ : Ici C.neck) =
        ⟨max R N, trine_neck_le_max C hN R⟩ := by
      apply Subtype.ext
      change (e t).val = max R N
      rw [he, max_eq_left hR.le]
    rw [K.nativeStrip_map b t]
    change stripMap (eval ⟨(e t).val, K.original_neck_le.trans (e t).property.le⟩) z = _
    rw [hneck]
    exact hMap z hz

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.eventually_trine_chart_of_moduliBrokenConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.eventually_trine_chart_of_moduliBrokenConverges
