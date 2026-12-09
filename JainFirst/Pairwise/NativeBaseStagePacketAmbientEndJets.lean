module

public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
public import JainFirst.Pairwise.NativeBaseStageProductDerivative
public import JainFirst.Pairwise.TrineSpatialNativeAmbientJets
public import JainFirst.Unconditional.SelectedEndJets.Interfaces
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Sobolev

/-! The local packet already accepts all-order native decay strictly above
its actual weight on every chord pair. Constant height ends convert those
estimates to ambient estimates at the same rate. The literal finite vertex
product then assembles the estimates, with one rate above δ for the fixed
original graph chord pair. No additional ambient cap, choice of another
packet, or reduction of the given analysis weight is used.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStage

open Floer Floer.V4 TrineAmbient TrineReindex NativeInterface.V2
open GraphCoefficients JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.PSS
open JainFirst.Unconditional.SelectedEndJets
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Bounds for the iterated within derivatives of the blocks bound the
literal indexed product derivative in the finite Pi norm. -/
theorem norm_iteratedFDerivWithin_of_finite_block_bounds
    {V Δ : Type} [Fintype V] [Fintype Δ] (e : (Σ _ : V, Fin 3) ≃ Δ)
    {f : (ℝ × ℝ) → Δ → Vec3} {S : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hf : ContDiffWithinAt ℝ ∞ f S z) (hS : UniqueDiffOn ℝ S) (hz : z ∈ S)
    (k : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hBlocks : ∀ v, ‖iteratedFDerivWithin ℝ k
      (fun w : ℝ × ℝ ↦ fun j : Fin 3 ↦ f w (e ⟨v, j⟩)) S z‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ k f S z‖ ≤ B := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro m
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).2
  intro d
  let v : V := (e.symm d).1
  let j : Fin 3 := (e.symm d).2
  have hd : e ⟨v, j⟩ = d := e.apply_symm_apply d
  let pr : (Δ → Vec3) →L[ℝ] (Fin 3 → Vec3) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (e ⟨v, i⟩)
  have he := pr.iteratedFDerivWithin_comp_left hf hS hz
    (show (k : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) by simp)
  have hm := congrArg (fun L ↦ L m j) he
  change iteratedFDerivWithin ℝ k (fun w : ℝ × ℝ ↦ fun i : Fin 3 ↦ f w (e ⟨v, i⟩)) S z m j =
    iteratedFDerivWithin ℝ k f S z m (e ⟨v, j⟩) at hm
  calc
    ‖iteratedFDerivWithin ℝ k f S z m d‖ =
        ‖iteratedFDerivWithin ℝ k
          (fun w : ℝ × ℝ ↦ fun i : Fin 3 ↦ f w (e ⟨v, i⟩)) S z m j‖ :=
      congrArg norm ((congrArg (fun i ↦ iteratedFDerivWithin ℝ k f S z m i) hd).symm.trans hm.symm)
    _ ≤ _ := (norm_le_pi_norm _ j).trans
      (ContinuousMultilinearMap.le_of_opNorm_le (hBlocks v) m)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL)

local notation "D" => (F.data aL)
local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ
local notation "ι" => sphereProductInclusion (Dart E)
local notation "ι₃" => trineSpatialInclusion
local notation "Chord" => mixedStageChord G (P.data ∅) ∅
local notation "C" v:max g:max => localBaseChord G φ F aL P v g
local notation "S" => Floer.closedStrip

/-- The selected local chord is the same literal path in its vertex block. -/
theorem toPi_localBaseChord_apply (v : V) (g : Chord) (t : ChordInterval) :
    toPi ((C v g).val t) = blockRestrict e v (g.val t) := by
  change toPi (toTuple (blockRestrict e v (g.val t))) = blockRestrict e v (g.val t)
  exact toPi_toTuple _

/-- The prescribed local height makes every original base chord constant,
coordinate by coordinate, without replacing the chord carrier. -/
theorem baseStage_chord_val_eq_start (g : Chord) (t : ChordInterval) :
    g.val t = g.val chordStart := by
  funext d
  let v : V := ((e).symm d).1
  let j : Fin 3 := ((e).symm d).2
  have hd : e ⟨v, j⟩ = d := (e).apply_symm_apply d
  obtain ⟨b, b', hc⟩ := firstSphereHeight_fourChord_classification D ε (F.height aL)
    P.local_pos P.local_lt_pi (C v g)
  have h := congrArg (fun p ↦ toPi p j) ((hc t).trans (hc chordStart).symm)
  change toPi ((C v g).val t) j = toPi ((C v g).val chordStart) j at h
  rw [toPi_localBaseChord_apply, toPi_localBaseChord_apply] at h
  change g.val t (e ⟨v, j⟩) = g.val chordStart (e ⟨v, j⟩) at h
  rwa [hd] at h

/-- The exact graph chord differences read out as the original factor
chord differences before any spatial derivative is taken. -/
theorem localBaseStrip_ambientEndDifference_apply {i o : Chord} (u : Strip (P.data ∅) i o)
    (out : Bool) (v : V) (z : ℝ × ℝ) (j : Fin 3) :
    (ι₃ (stripMap (localBaseStrip G φ F aL P v u).map z) -
      ι₃ ((if out then C v o else C v i).val (chordParameter z.2))) j =
    (ι (stripMap u.map z) - ι ((if out then o else i).val (chordParameter z.2))) (e ⟨v, j⟩) := by
  have hu : toPi (stripMap (localBaseStrip G φ F aL P v u).map z) =
      blockRestrict e v (stripMap u.map z) := by
    rw [localBaseStrip_map]
    change toPi (toTuple (blockRestrict e v (stripMap u.map z))) = _
    exact toPi_toTuple _
  have hg : toPi ((if out then C v o else C v i).val (chordParameter z.2)) =
      blockRestrict e v ((if out then o else i).val (chordParameter z.2)) := by
    cases out <;> exact toPi_localBaseChord_apply G φ F aL P v _ _
  simp only [Pi.sub_apply, trineSpatialInclusion, Function.comp_apply, sphereProductInclusion,
    hu, hg, blockRestrict]

/-- At every accepted weight, for every original graph chord pair, the
actual physical ambient end jets hold at one rate above that weight. A
finite minimum of the accepted local spectral gaps is the only bound. -/
theorem baseStage_ambientQuotientEndJets_of_pairAcceptance
    {δ : ℝ} {gap : HamiltonianChord D globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance D ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow D 0) gap)
    (i o : Chord) : ∃ rate : ℝ, δ < rate ∧ AmbientEndJets G (P.data ∅) ∅ i o rate := by
  classical
  obtain ⟨_, hδ, _, _, _, _, _, _, hDecay, _, _⟩ := hAcc
  let g : V → ℝ := fun v ↦ min (gap (C v i)) (gap (C v o))
  have hLocal (v : V) : ChordDecayAcceptance D (C v i) (C v o) δ (g v) := hDecay _ _
  have hGap (v : V) : δ < g v := (hLocal v).1.2
  obtain ⟨rate, hδr, hrGap⟩ : ∃ rate : ℝ, δ < rate ∧ ∀ v, rate < g v := by
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨δ + 1, by linarith, fun w ↦ (hV.false w).elim⟩
    · obtain ⟨v⟩ := hV
      obtain ⟨v₀, _, hv₀⟩ := Finset.univ.exists_min_image g ⟨v, Finset.mem_univ _⟩
      obtain ⟨rate, hδr, hrg⟩ := exists_between (hGap v₀)
      exact ⟨rate, hδr, fun w ↦ hrg.trans_le (hv₀ w (Finset.mem_univ _))⟩
  refine ⟨rate, hδr, ?_⟩
  intro u out k
  have hLocalBound (v : V) : ∃ B R : ℝ, 0 ≤ B ∧ 0 ≤ R ∧
      ∀ s t, t ∈ Icc (0 : ℝ) 1 → (if out then s ≤ -R else R ≤ s) →
        ‖iteratedFDerivWithin ℝ k (fun z : ℝ × ℝ ↦ fun j : Fin 3 ↦
          (ι (stripMap u.map z) - ι ((if out then o else i).val (chordParameter z.2)))
            (e ⟨v, j⟩)) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
    let uv := localBaseStrip G φ F aL P v u
    have hvDecay := (hLocal v).2 rate hδr (hrGap v) uv
    obtain ⟨a₀, b₀, hi⟩ := firstSphereHeight_fourChord_classification D ε (F.height aL)
      P.local_pos P.local_lt_pi (C v i)
    obtain ⟨a₁, b₁, ho⟩ := firstSphereHeight_fourChord_classification D ε (F.height aL)
      P.local_pos P.local_lt_pi (C v o)
    let a (out : Bool) := if out then globalArcEndPoint a₁ b₁ else globalArcEndPoint a₀ b₀
    have ha (out : Bool) (t : ChordInterval) : (if out then C v o else C v i).val t = a out := by
      cases out
      · exact hi t
      · exact ho t
    have h := exists_trineSpatialAmbientChordJets_of_decay uv (hδ.trans hδr) hvDecay a ha out k
    have he : (fun z : ℝ × ℝ ↦ ι₃ (stripMap uv.map z) -
        ι₃ ((if out then C v o else C v i).val (chordParameter z.2))) =
        fun z : ℝ × ℝ ↦ fun j : Fin 3 ↦
          (ι (stripMap u.map z) - ι ((if out then o else i).val (chordParameter z.2)))
            (e ⟨v, j⟩) := by
      funext z j
      exact localBaseStrip_ambientEndDifference_apply G φ F aL P u out v z j
    rwa [he] at h
  choose B R hB hR hTail using hLocalBound
  let B₀ := ∑ v, B v
  let R₀ := ∑ v, R v
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun v _ ↦ hB v
  have hR₀ : 0 ≤ R₀ := Finset.sum_nonneg fun v _ ↦ hR v
  have hBR (v : V) : B v ≤ B₀ := Finset.single_le_sum (fun w _ ↦ hB w) (Finset.mem_univ v)
  have hRR (v : V) : R v ≤ R₀ := Finset.single_le_sum (fun w _ ↦ hR w) (Finset.mem_univ v)
  let f (z : ℝ × ℝ) :=
    ι (stripMap u.map z) - ι ((if out then o else i).val (chordParameter z.2))
  have he : f = fun z : ℝ × ℝ ↦ ι (stripMap u.map z) - ι ((if out then o else i).val chordStart) := by
    funext z
    change ι (stripMap u.map z) - ι ((if out then o else i).val (chordParameter z.2)) = _
    rw [baseStage_chord_val_eq_start G φ F aL P]
  have hf : ContDiffOn ℝ ∞ f S := by
    rw [he]
    exact ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn u.smooth).contDiffOn.sub
      contDiffOn_const
  refine ⟨B₀, R₀, hB₀, hR₀, fun s t ht hs ↦ ?_⟩
  change ‖iteratedFDerivWithin ℝ k f S (s, t)‖ ≤ B₀ * Real.exp (-rate * |s|)
  have hz : (s, t) ∈ S := ⟨ht.1, ht.2⟩
  apply norm_iteratedFDerivWithin_of_finite_block_bounds e (hf _ hz)
    uniqueDiffOn_closedStrip hz k (mul_nonneg hB₀ (Real.exp_pos _).le)
  intro v
  have hsv : if out then s ≤ -R v else R v ≤ s := by
    cases out
    · exact (hRR v).trans hs
    · exact hs.trans (neg_le_neg (hRR v))
  exact (hTail v s t ht hsv).trans (mul_le_mul_of_nonneg_right (hBR v) (Real.exp_pos _).le)

/-- Every original local packet, rather than only packets picked below a
new cap, supplies the literal same-weight base quotient end-jet input. -/
theorem baseStage_ambientQuotientEndJets_of_originalLocalPacket
    {rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL) (i o : Chord) :
    ∃ γ : ℝ, δ < γ ∧ AmbientEndJets G (P.data ∅) ∅ i o γ := by
  obtain ⟨gap, hAcc, _⟩ := originalLocalPacket_nativeFields ε hε hπ rate δ F aL hPacket
  exact baseStage_ambientQuotientEndJets_of_pairAcceptance G φ F aL P hAcc i o

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.baseStage_ambientQuotientEndJets_of_pairAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.baseStage_ambientQuotientEndJets_of_pairAcceptance

/-- info: 'JainFirst.Pairwise.NativeBaseStage.baseStage_ambientQuotientEndJets_of_originalLocalPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.baseStage_ambientQuotientEndJets_of_originalLocalPacket

/-- info: 'JainFirst.Pairwise.NativeBaseStage.norm_iteratedFDerivWithin_of_finite_block_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.norm_iteratedFDerivWithin_of_finite_block_bounds

/-- info: 'JainFirst.Pairwise.NativeBaseStage.toPi_localBaseChord_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.toPi_localBaseChord_apply

/-- info: 'JainFirst.Pairwise.NativeBaseStage.baseStage_chord_val_eq_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.baseStage_chord_val_eq_start

/-- info: 'JainFirst.Pairwise.NativeBaseStage.localBaseStrip_ambientEndDifference_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.localBaseStrip_ambientEndDifference_apply
