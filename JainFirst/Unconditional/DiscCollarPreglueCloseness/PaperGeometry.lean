module

public import JainFirst.Native.NativeDiscFacePreglueOrdinary
public import JainFirst.Native.NativeDiscFacePreglueTrineFibre
public import JainFirst.Pairwise.GraphVertexNativeEnergy
public import JainFirst.Pairwise.GraphStageNativeMaslov
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness
public import JainFirst.GraphNativeStripConcentration
public import JainFirst.Pairwise.TrineHeightSelectedProfiles
public import JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Native.NativeDiscFacePreglueFibre

/-!
# Original area and end discreteness for the paper's disc carriers

The original Maslov-two representative has area `2π` by the already proved
monotonicity identity. The entire native chord-start locus is discrete by
finiteness of the original chord carrier. No additional geometric premise
is added to the global preglue comparison.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 NativeDiscFacePreglue
  NativeInterface.V2 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
  OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

section Ordinary

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)

/-- The literal original fibre representative has its native Maslov-two area,
on either side of every ordinary stage, including the empty stage. -/
theorem ordinaryFibreDisc_area_two_pi
    {x : mixedStageChord G (P.data s) s} {upper : Bool}
    (a : OrdinaryFaceFibre G φ P s x upper) :
    (fibreDisc a).disc.area (sphereProductForm (Dart E)) = 2 * Real.pi := by
  have hμ := fibreDisc_maslov a
  cases upper with
  | false =>
      have h := GraphCoefficients.graphVertexDisc_area_eq_pi_nativeMaslov G φ (fibreDisc a).disc
      change mixedStageDiscMaslov G φ none (fibreDisc a).disc.relClass = 2 at hμ
      change (fibreDisc a).disc.area (sphereProductForm (Dart E)) =
        Real.pi * (mixedStageDiscMaslov G φ none (fibreDisc a).disc.relClass : ℝ) at h
      rw [hμ] at h
      convert h using 1
      push_cast
      ring
  | true =>
      have h := NativeGraphStage.disc_area_eq_pi_mul_maslov G φ s (fibreDisc a).disc
      change mixedStageDiscMaslov G φ (some s) (fibreDisc a).disc.relClass = 2 at hμ
      change (fibreDisc a).disc.area (sphereProductForm (Dart E)) =
        Real.pi * (mixedStageDiscMaslov G φ (some s) (fibreDisc a).disc.relClass : ℝ) at h
      rw [hμ] at h
      convert h using 1
      push_cast
      ring

/-- Discreteness of the complete original chord-start locus, with no
restriction to a selected finite subset or to nonempty stages. -/
theorem ordinaryDisc_chordInitial_discrete :
    IsDiscrete (G.vertexConstraint ∩ chordFlow (P.data s) 0 1 ⁻¹' edgeStage s) := by
  let := chordFiniteness G φ axes F aL P s
  let : Finite (chordInitialPoints (P.data s) G.vertexConstraint (edgeStage s)) :=
    Finite.of_equiv (HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s))
      (chordInitialEquiv (P.data s) (sphereProductForm_isSymplectic (Dart E)).isNondegenerate)
  change IsDiscrete (chordInitialPoints (P.data s) G.vertexConstraint (edgeStage s))
  exact (Set.toFinite _).isDiscrete

end Ordinary

section Trine

variable {εL : ℝ} (F : TrineKleinHilbertHeightFamily εL)
  (aL : JainFirst.Analysis.HilbertParameters)

/-- The original trine/equator marked representative has area `2π` on
both original sides. -/
theorem trineFibreDisc_area_two_pi
    {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {upper : Bool}
    (a : TrineFaceFibre F aL x upper) :
    (fibreDisc a).disc.area trineProductForm = 2 * Real.pi := by
  have hμ := fibreDisc_maslov a
  cases upper with
  | false =>
      have h := trineNativeBoundaryDisc_area_eq_pi_mul_maslov false (fibreDisc a).disc
      change trineNativeBoundaryMaslov false (fibreDisc a).disc.relClass = 2 at hμ
      change (fibreDisc a).disc.area trineProductForm =
        Real.pi * (trineNativeBoundaryMaslov false (fibreDisc a).disc.relClass : ℝ) at h
      rw [hμ] at h
      convert h using 1
      push_cast
      ring
  | true =>
      have h := trineNativeBoundaryDisc_area_eq_pi_mul_maslov true (fibreDisc a).disc
      change trineNativeBoundaryMaslov true (fibreDisc a).disc.relClass = 2 at hμ
      change (fibreDisc a).disc.area trineProductForm =
        Real.pi * (trineNativeBoundaryMaslov true (fibreDisc a).disc.relClass : ℝ) at h
      rw [hμ] at h
      convert h using 1
      push_cast
      ring

/-- The original admissible local-height range gives the required full
chord-start discreteness. These are the bounds already used by the paper. -/
theorem trineDisc_chordInitial_discrete (hε : 0 < εL) (hπ : εL < Real.pi) :
    IsDiscrete (globalTrine ∩ chordFlow (F.data aL) 0 1 ⁻¹' globalEquators) :=
  prescribedHeight_chordInitial_discrete εL (F.data aL) (F.height aL) hε hπ

end Trine

end JainFirst.Unconditional.DiscCollarPreglueCloseness
