module

public import JainFirst.Pairwise.NativeBaseStageProductDerivative
public import JainFirst.Pairwise.TrineReindexedModuli
public import JainFirst.Floer.SplitProductIsolatedFactors
public import JainFirst.Unconditional.PSS.NaryIsolatedActiveFactor
import all JainFirst.Pairwise.NativeBaseStageProductDerivative
import all JainFirst.Pairwise.TrineReindexedModuli
import all JainFirst.Pairwise.TrineReindexedStrips
import all JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Pairwise.TrineLowEnergyWeights
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore

/-! Read the actual isolated factors of a specified original base strip in
the exact local coordinates used by the retained product section. These
homeomorphisms change only coordinate grouping and boundary-set notation;
there is no Hamiltonian straightening, weight change or replacement strip.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStage

open Floer Floer.V4 Floer.SplitProduct TrineAmbient TrineReindex NativeInterface.V2
open GraphCoefficients JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL)

local notation "D" => (F.data aL)
local notation "e" => vertexDartEquiv G φ
local notation "A" => (fun _ : V ↦ piData D)
local notation "H" => baseHamiltonian G φ axes F aL P
local notation "J" => baseComplexStructure G φ axes F aL P
local notation "L" => mem_vertexConstraint_iff G φ
local notation "U" => mem_base_torus G φ
local notation "cr" => chordRestrict e A (P.data ∅) H L U
local notation "bS" => blockStrip e A (P.data ∅) H J L U
local notation "Chord" => HamiltonianChord (P.data ∅) G.vertexConstraint (edgeStage (∅ : Finset E))

/-- The factor readout homeomorphism on full actual strip spaces. -/
def localBaseStripReadout (v : V) (i o : Chord) :
    Strip (piData D) (cr v i) (cr v o) ≃ₜ
      Strip D (localBaseChord G φ F aL P v i) (localBaseChord G φ F aL P v o) :=
  (stripHomeomorph D).trans (nativeLabelStripHomeomorph
    (x := localBaseChord G φ F aL P v i) (y := localBaseChord G φ F aL P v o)).symm

/-- The same readout on the original translation quotients. -/
def localBaseModuliReadout (v : V) (i o : Chord) :
    StripModuli (cr v i) (cr v o) ≃ₜ
      StripModuli (localBaseChord G φ F aL P v i) (localBaseChord G φ F aL P v o) :=
  (moduliHomeomorph D).trans (nativeLabelModuliHomeomorph
    (x := localBaseChord G φ F aL P v i) (y := localBaseChord G φ F aL P v o)).symm

/-- Nonstationarity is unchanged on each literal factor. -/
theorem localBaseStrip_nonstationary_iff (v : V) {i o : Chord} (u : Strip (P.data ∅) i o) :
    (localBaseStrip G φ F aL P v u).Nonstationary ↔ (bS v u).Nonstationary := by
  change (tupleStrip D (bS v u)).Nonstationary ↔ (bS v u).Nonstationary
  exact tupleStrip_nonstationary_iff D _

/-- Stationarity is unchanged on each literal factor. -/
theorem localBaseStrip_stationary_iff (v : V) {i o : Chord} (u : Strip (P.data ∅) i o) :
    StationaryStrip D (localBaseStrip G φ F aL P v u) ↔
      StationaryStrip (piData D) (bS v u) := by
  simp only [stationaryStrip_iff_not_nonstationary, localBaseStrip_nonstationary_iff]

/-- The quotient readout retains the actual representative's map. -/
theorem localBaseModuliReadout_stripPoint (v : V) {i o : Chord} (u : Strip (P.data ∅) i o)
    (hv : (bS v u).Nonstationary) :
    localBaseModuliReadout G φ F aL P v i o
        (stripPoint (piData D) (cr v i) (cr v o) ⟨bS v u, hv⟩) =
      stripPoint D (localBaseChord G φ F aL P v i) (localBaseChord G φ F aL P v o)
        ⟨localBaseStrip G φ F aL P v u,
          (localBaseStrip_nonstationary_iff G φ F aL P v u).2 hv⟩ := by
  let e' := nativeLabelModuliHomeomorph
    (x := localBaseChord G φ F aL P v i) (y := localBaseChord G φ F aL P v o)
  let q := (⟨bS v u, hv⟩ : {u : Strip (piData D) (cr v i) (cr v o) // u.Nonstationary})
  let q' := (⟨localBaseStrip G φ F aL P v u,
    (localBaseStrip_nonstationary_iff G φ F aL P v u).2 hv⟩ :
    {u : Strip D (localBaseChord G φ F aL P v i) (localBaseChord G φ F aL P v o) // u.Nonstationary})
  apply e'.injective
  change e' (e'.symm (moduliHomeomorph D (Quotient.mk _ q))) = e' (Quotient.mk _ q')
  rw [e'.apply_symm_apply, moduliHomeomorph_mk]
  change Quotient.mk _ (movingStripHomeomorph D q) =
    Quotient.mk _ (nativeLabelNonstationaryHomeomorph q')
  congr 1

/-- Isolation of the actual active factor transports to the exact local
strip and native ends used by `baseProductSectionChart`. -/
theorem localBaseStrip_quotient_isolated_iff (v : V) {i o : Chord} (u : Strip (P.data ∅) i o)
    (hv : (bS v u).Nonstationary) :
    IsOpen (Set.singleton (stripPoint D (localBaseChord G φ F aL P v i) (localBaseChord G φ F aL P v o)
      ⟨localBaseStrip G φ F aL P v u,
        (localBaseStrip_nonstationary_iff G φ F aL P v u).2 hv⟩) : Set _) ↔
    IsOpen (Set.singleton (stripPoint (piData D) (cr v i) (cr v o) ⟨bS v u, hv⟩) : Set _) := by
  let q := stripPoint (piData D) (cr v i) (cr v o) ⟨bS v u, hv⟩
  have h := (localBaseModuliReadout G φ F aL P v i o).isOpen_image (s := {q})
  rw [Set.image_singleton] at h
  have hq := localBaseModuliReadout_stripPoint G φ F aL P v u hv
  change localBaseModuliReadout G φ F aL P v i o q = _ at hq
  rw [hq] at h
  exact h

/-- Openness of inactive full-strip singletons transports on their actual
parametrized carriers, not merely on a quotient subset. -/
theorem localBaseStrip_isOpen_singleton_iff (v : V) {i o : Chord} (u : Strip (P.data ∅) i o) :
    IsOpen ({localBaseStrip G φ F aL P v u} : Set _) ↔
      IsOpen ({bS v u} : Set _) := by
  have h := (localBaseStripReadout G φ F aL P v i o).isOpen_image (s := {bS v u})
  rw [Set.image_singleton] at h
  exact h

/-- Every specified isolated original base-stage representative has an
actual isolated moving `localBaseStrip` and stationary open inactive local
strips. This needs no index, chart comparison or weight assumption. -/
theorem exists_isolated_localBaseStrip_factor {i o : Chord}
    (u : {u : Strip (P.data ∅) i o // u.Nonstationary})
    (hq : IsOpen ({stripPoint (P.data ∅) i o u} : Set (StripModuli i o))) :
    ∃ (v : V) (hv : (localBaseStrip G φ F aL P v u.val).Nonstationary),
      IsOpen (Set.singleton (stripPoint D (localBaseChord G φ F aL P v i) (localBaseChord G φ F aL P v o)
        ⟨localBaseStrip G φ F aL P v u.val, hv⟩) : Set _) ∧
      ∀ w, w ≠ v → StationaryStrip D (localBaseStrip G φ F aL P w u.val) ∧
        IsOpen ({localBaseStrip G φ F aL P w u.val} : Set _) := by
  obtain ⟨v, hv, hActive, hInactive⟩ :=
    exists_isolated_active_factor e A (P.data ∅) H J L U u hq
  refine ⟨v, (localBaseStrip_nonstationary_iff G φ F aL P v u.val).2 hv,
    (localBaseStrip_quotient_isolated_iff G φ F aL P v u.val hv).2 hActive, ?_⟩
  intro w hw
  exact ⟨(localBaseStrip_stationary_iff G φ F aL P w u.val).2 (hInactive w hw).1,
    (localBaseStrip_isOpen_singleton_iff G φ F aL P w u.val).2 (hInactive w hw).2⟩

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.exists_isolated_localBaseStrip_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.exists_isolated_localBaseStrip_factor
