module

public import JainFirst.Pairwise.NativeBaseStageRetainedProductChoice
public import JainFirst.Pairwise.NativeBaseStagePacketLocalFredholm
public import JainFirst.Pairwise.TrineSpatialDerivativeUniqueness
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! The exact local moving chart of the common retained product has its
actual certified native index at the original packet weight. Neither an
auxiliary weight interval nor a replacement chart is used. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeBaseStage

open Floer Floer.V4 TrineAmbient NativeInterface.V2 GraphCoefficients OrdinaryStageBase
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace TrineSpatialJetFeatures := FiniteDimensional.proper ℝ _
local instance : ProperSpace TrineArcFibre := FiniteDimensional.proper ℝ _

/-- At the given pair weight, replace neither chart nor center. The
auxiliary native Fredholm witness uses exactly the canonical transport
retained by the given chart. Their two completed operators are equal. -/
theorem localSectionInitialModel_moving_nativeIndex_of_pairAcceptance
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (F : TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)
    {δ : ℝ} {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    {i o : HamiltonianChord (F.data aL) globalTrine globalEquators}
    (u : Strip (F.data aL) i o) (hu : u.Nonstationary)
    (c : StripSectionChart (F.data aL) i o 4 δ) (b : StripW1p δ c.planes 4)
    (hModel : LocalSectionInitialModel u c b) :
    (fderiv ℝ c.sectionMap b).IsFredholm ∧
      ∃ T : StripProductTransport (trineSpatialIndexedMap u.map),
        (∀ j, SphereStripCertifiedTails (stripSphereCoordinate (trineSpatialIndexedMap u.map) j)
          (T.coords j).matrix) ∧
        TrineSpatialSectionHasIndex u T δ (fderiv ℝ c.sectionMap b).index := by
  obtain ⟨T, hCert, bg, S, U, hU, hG, hF, hJet, hBg, _, _, hChart, hCenter⟩ := hModel.1 hu
  subst c
  have hb : b = 0 := eq_of_heq hCenter
  subst b
  obtain ⟨n, hIndex⟩ := trineHeight_actualIndex_of_pairAcceptance hε hπ F aL hAcc u T hCert
  have hSaved := hIndex
  obtain ⟨bg', S', U', hU', hG', hF', hJet', hBg', _, _, _, _, _, hFred', hn⟩ := hIndex
  have hEq := trineSpatialLinearization_eq u T S S' bg bg' U U' hU hU' hG hF hG' hF'
    hBg hBg' hJet hJet'
  let sec := S.spatialSection bg U hU _ _ hG hF
  have hD := S.spatialSection_hasFDerivAt_zero bg U hU _ _ hG hF hBg
  change (fderiv ℝ sec 0).IsFredholm ∧
    ∃ T' : StripProductTransport (trineSpatialIndexedMap u.map),
      (∀ j, SphereStripCertifiedTails (stripSphereCoordinate (trineSpatialIndexedMap u.map) j)
        (T'.coords j).matrix) ∧ TrineSpatialSectionHasIndex u T' δ (fderiv ℝ sec 0).index
  dsimp only [sec]
  rw [hD.fderiv, hEq, hn]
  exact ⟨hFred', T, hCert, hSaved⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
  {δ : ℝ}

local notation "Chord" => HamiltonianChord (P.data ∅) G.vertexConstraint (edgeStage (∅ : Finset E))

/-- The shared retained product already carries the canonical data
needed to assign the exact native index to any of its moving factors. -/
theorem RetainedBaseProductChoice.moving_nativeIndex_of_pairAcceptance
    {i o : Chord} {u : Strip (P.data ∅) i o}
    (Q : RetainedBaseProductChoice G φ F aL P δ i o u)
    {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    (v : V) (hu : (localBaseStrip G φ F aL P v u).Nonstationary) :
    (fderiv ℝ (Q.localChart v).sectionMap (Q.localCenter v)).IsFredholm ∧
      ∃ T : StripProductTransport (trineSpatialIndexedMap (localBaseStrip G φ F aL P v u).map),
        (∀ j, SphereStripCertifiedTails
          (stripSphereCoordinate (trineSpatialIndexedMap (localBaseStrip G φ F aL P v u).map) j)
          (T.coords j).matrix) ∧
        TrineSpatialSectionHasIndex (localBaseStrip G φ F aL P v u) T δ
          (fderiv ℝ (Q.localChart v).sectionMap (Q.localCenter v)).index := by
  exact localSectionInitialModel_moving_nativeIndex_of_pairAcceptance P.local_pos P.local_lt_pi F aL
    hAcc _ hu (Q.localChart v) (Q.localCenter v) (Q.localModel v)

/-- The stationary law for the literal accepted factor is always available
at the original weight. No analytic cap or canonical moving gauge is
introduced for the stationary section. -/
theorem RetainedBaseProductChoice.stationary_index_zero
    {i o : Chord} {u : Strip (P.data ∅) i o}
    (Q : RetainedBaseProductChoice G φ F aL P δ i o u)
    (v : V) (hu : ¬ (localBaseStrip G φ F aL P v u).Nonstationary) :
    (fderiv ℝ (Q.localChart v).sectionMap (Q.localCenter v)).IsFredholm ∧
      (fderiv ℝ (Q.localChart v).sectionMap (Q.localCenter v)).index = 0 := (Q.localModel v).2 hu

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.localSectionInitialModel_moving_nativeIndex_of_pairAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.localSectionInitialModel_moving_nativeIndex_of_pairAcceptance

/-- info: 'JainFirst.Pairwise.NativeBaseStage.RetainedBaseProductChoice.moving_nativeIndex_of_pairAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.RetainedBaseProductChoice.moving_nativeIndex_of_pairAcceptance

/-- info: 'JainFirst.Pairwise.NativeBaseStage.RetainedBaseProductChoice.stationary_index_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.RetainedBaseProductChoice.stationary_index_zero
