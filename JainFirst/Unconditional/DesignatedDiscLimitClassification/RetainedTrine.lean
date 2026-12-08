module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.ChainEnergySplit
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.TrineIndexMass
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.OneDiscOriginalChords
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.StationaryMarks
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedTrine
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.PhysicalHeightWitness
public import JainFirst.Pairwise.TrineHeightCriticalDiscIndex
import all JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine
import all JainFirst.Unconditional.NativeRetainedUnaryGeometry.Core

/-! The actual local-S instance at the original initial relative-chain
weight. No smaller or newly selected weight is used; the original
selector can retain exactly this property before choosing its datum. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedTrine

open Floer Floer.V4 Floer.SplitProduct JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.TrineReindex
open JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov
open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine JainFirst.Unconditional.Extraction
open JainFirst.Unconditional.DesignatedBrokenPairLimits

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {ε rate δ : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
  (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
local notation "D" => geometry F aL
local notation "X" => (![false,true] : Fin 2 → Bool)
local notation "J" => boundaryStructure
local notation "L" => stripLabels globalTrine globalEquators

theorem trine_given_bubbled_limit_is_original_stationary_disc
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    {input output : HamiltonianChord (F.data aL) globalTrine globalEquators}
    {u : ℕ → (D).Configurations X (unaryInputs D false true input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X (unaryInputs D false true input) output u B)
    (hBubble : (nativeBubbleVertices B).Nonempty)
    (hSrc : ∀ n,∃ T : StripProductTransport (trineSpatialIndexedMap (toStrip F aL input output (u n)).val.map),
      (∀ j,SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (toStrip F aL input output (u n)).val.map) j)
        (T.coords j).matrix) ∧
      TrineSpatialSectionHasIndex (toStrip F aL input output (u n)).val T δ 2) :
    input = output ∧
    (∃ (vDisc : Fin (B.val.edges+1)) (side : Bool)
      (d : HolomorphicDisc triangleModel (L side) (J side)),
      boundaryMaslov side d.val.relClass = 2 ∧
      Nonempty (NativeOneDiscShape B false true side d vDisc)) ∧
    ∀ᶠ n : ℕ in atTop, (D).configurationClass X (unaryInputs D false true input) output (u n) =
      B.class D J := by
  classical
  obtain ⟨gap,hAcc,hRegular⟩ := originalLocalPacket_nativeFields ε hε hπ rate δ F aL hPacket
  let src n := (toStrip F aL input output (u n)).val
  choose T hT using hSrc
  obtain ⟨p,c,hc,hH⟩ := trine_retained_hamiltonian_nonzero hε F aL
  let hU := markedStripData F aL
  have hNoOne := native_bubbled_limit_no_one_end L (F.data aL)
    triangleProductStructure triangleProductStructure_compatible J h p hc hH
  obtain ⟨C⟩ := native_bubbled_limit_ordered_main_chain (F.data aL) hU
    (fun _ _ ↦ rfl) p hc hH (by decide) h hNoOne
  have hRead n : (src n).energy = (u n).val.2.solution.energy := (readback F aL input output (u n)).2.1
  have hFixed (n : ℕ) : (u n).val.2.solution.energy = (u 0).val.2.solution.energy := by
    have hE := hRelative input output (src n) (T n) 2 (hT n).1 (hT n).2
      0 (fun _ ↦ input) (fun _ ↦ output) (fun _ ↦ src 0) (fun _ ↦ T 0) (fun _ ↦ 2)
      (fun _ ↦ (hT 0).1) (fun _ ↦ (hT 0).2) rfl (fun j ↦ j.elim0) rfl
    change (src n).energy - (∑ _j : Fin 1,(src 0).energy) =
      Real.pi * (((2:ℤ) - ∑ _j : Fin 1,(2:ℤ) : ℤ) : ℝ) at hE
    simp only [Fin.sum_univ_one,sub_self,Int.cast_zero,mul_zero] at hE
    exact (hRead n).symm.trans ((sub_eq_zero.1 hE).trans (hRead 0))
  obtain ⟨hConserve,hClass⟩ := native_limit_energy_and_eventual_integral_class h hFixed
  have hJ (side : Bool) : trineProductForm.Tames (J side) := triangleProductStructure_compatible.tames
  have hDG (side : Bool) (_ : side = X 0 ∨ side = X 1)
      (d : HolomorphicDisc triangleModel (L side) (J side)) (hn : d.val.Nonconstant) :
      2 * Real.pi ≤ d.val.area trineProductForm := by
    cases side
    · exact nativeTrineLabelTame_two_pi_le_disc_area false (hJ false) d hn
    · exact nativeTrineLabelTame_two_pi_le_disc_area true (hJ true) d hn
  have hSG (Q : SmoothAlmostComplexStructure triangleModel TrineProduct)
      (hQ : trineProductForm.Tames Q) (s : HolomorphicSphere Q) (hn : ∃ p q,s.val p ≠ s.val q) :
      2 * Real.pi < s.area trineProductForm :=
    (by linarith [Real.pi_pos] : 2 * Real.pi < 4 * Real.pi).trans_le
      (globalTrineProductTame_four_pi_le_sphere_area hQ s hn)
  obtain ⟨hCost,hOne⟩ := native_first_bubble_mass_unique_disc h hNoOne hBubble hJ
    (by positivity : 0 < 2 * Real.pi) hDG hSG
  obtain ⟨hEnds,_,_,_⟩ := unary_bubbled_main_spine h hNoOne
  have hMass : (src 0).energy = (∑ i,(C.strip i).energy) + nativeBubbleMass B :=
    (hRead 0).trans (hConserve.symm.trans (C.original_energy_split hEnds))
  have hSpatial (i : Fin (C.N+1)) :
      ∃ S : StripProductTransport (trineSpatialIndexedMap (C.strip i).map),
        (∀ j,SphereStripCertifiedTails
          (stripSphereCoordinate (trineSpatialIndexedMap (C.strip i).map) j) (S.coords j).matrix) ∧
        ∃ k : ℤ,TrineSpatialSectionHasIndex (C.strip i) S δ k := by
    let w := C.strip i
    have hSmooth : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) (sphereProductModel (Fin 3)) ∞
        (stripMap (trineSpatialIndexedMap w.map)) closedStrip :=
      contMDiff_toPi.comp_contMDiffOn w.smooth
    obtain ⟨S,hCert⟩ := exists_stripProductTransport_certified (trineSpatialIndexedMap w.map) hSmooth
    exact ⟨S,hCert,trineHeight_actualIndex_of_pairAcceptance hε hπ F aL hAcc w S hCert⟩
  choose S hS using hSpatial
  choose k hk using fun i ↦ (hS i).2
  obtain ⟨hExact,hZero⟩ := trine_index_two_real_bubble_mass hε hπ F aL hAcc hRegular hRelative
    (src 0) (T 0) (hT 0).1 (hT 0).2 (fun i ↦ (C.raw i).input) (fun i ↦ (C.raw i).output)
    C.strip S k (fun i ↦ (hS i).1) hk C.output_chord C.matched_chords C.input_chord
    (nativeBubbleMass B) hMass hCost
  obtain ⟨vDisc,side,d,hd,_,hdArea,hOther⟩ := hOne hExact.le
  have hμ : boundaryMaslov side d.val.relClass = 2 := by
    cases side
    · exact (trineNativeBoundaryDisc_area_eq_two_pi_iff false d.val).1 hdArea
    · exact (trineNativeBoundaryDisc_area_eq_two_pi_iff true d.val).1 hdArea
  have hZero' (v : Fin (B.val.edges+1)) (h₂ : ((B.val.component v).ends D J).length = 2) :
      (B.val.component v).energy D J = 0 := by
    obtain ⟨i,rfl⟩ := (C.contains_all v).2 h₂
    exact (C.physical_energy i).symm.trans (hZero i).2.2
  obtain ⟨A⟩ := native_prune_saturated_bubbled_limit h hU hNoOne
    (fun v hv ↦ native_bubbled_unary_raw_main (F.data aL) hU (fun _ _ ↦ rfl) p hc hH h v hv)
    hZero' vDisc side d hd (fun v hv hl ↦ hOther v hv ((mem_nativeBubbleVertices B v).2 hl))
  have ⟨hIn,hOut⟩ := A.original_outgoing_incoming (by decide) h
  have hDiag := (raw_unary_stationary_surface_map hU A.strip A.main_energy_zero).1
  exact ⟨hIn.symm.trans (hDiag.trans hOut),⟨vDisc,side,d,hμ,⟨A⟩⟩,hClass⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedTrine

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedTrine.trine_given_bubbled_limit_is_original_stationary_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedTrine.trine_given_bubbled_limit_is_original_stationary_disc
