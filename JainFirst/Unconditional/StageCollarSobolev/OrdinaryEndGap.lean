module

public import JainFirst.Unconditional.SelectedWeight.Interfaces
public import JainFirst.Pairwise.OrdinaryStagePreglue

/-! Recover the spectral gap from the original ordinary stage end data,
including the registered base product gap rather than a new weight. -/

@[expose] public noncomputable section

open Manifold TauCeti
open scoped ENNReal Manifold

namespace JainFirst.Unconditional.StageCollarSobolev

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.NativeInterface JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}

local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex

/-- At the unchanged selected weight, both original ends have their
actual spectral certificates, and their minimum is still above δ. -/
theorem ordinaryOriginalPairGap
    (hw : StageWeight G φ P δ)
    (hBase : BaseStageNativeAdmissible G φ a F aL δ)
    (s : Finset E) (i o : mixedStageChord G (P.data s) s) :
    ∃ gi go, AdmissibleWeight δ (min gi go) ∧
      EndSpectralRealization (P.data s) B₀ (nativeStageBrane s) (chordFlow (P.data s) 0) i gi ∧
      EndSpectralRealization (P.data s) B₀ (nativeStageBrane s) (chordFlow (P.data s) 0) o go := by
  by_cases hs : s = ∅
  · subst s
    obtain ⟨gi,hi,hgi⟩ := hBase P i
    obtain ⟨go,ho,hgo⟩ := hBase P o
    exact ⟨gi,go,⟨hi.1,lt_min hi.2 ho.2⟩,hgi,hgo⟩
  · have hstage := OrdinaryStagePreglue.heightStage_of_chord G φ P hs i
    have hpair := (hw.2.1 s hstage i o).1
    obtain ⟨gi,hi,hgi⟩ := hpair.1.1
    obtain ⟨go,ho,hgo⟩ := hpair.2.1
    exact ⟨gi,go,⟨hi.1,lt_min hi.2 ho.2⟩,hgi,hgo⟩

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.ordinaryOriginalPairGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.ordinaryOriginalPairGap
