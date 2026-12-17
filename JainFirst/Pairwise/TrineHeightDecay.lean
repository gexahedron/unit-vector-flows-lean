module

public import JainFirst.Pairwise.TrineHeightTailC1
public import JainFirst.Floer.V4.PairExistence.ChordAutonomousTailJets
public import JainFirst.Floer.V4.PairExistence.ChordNativeDecayTransport
import all JainFirst.Pairwise.TrineHeightTailC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.PairExistence.ChordEndWindowRates
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Native all-orders decay for the first-sphere height

The fixed transverse tail charts give quantitative C¹ decay. Boundary and
interior regularity then give every mixed derivative at the same rate, and
Hamiltonian-flow transport gives the original native chord-asymptotics
predicate. The common rate is chosen before the compatible datum.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "B" => trineArcBrane
local notation "hω" => isSymplectic_trineProductForm
local notation "J₀" => triangleProductStructure
set_option quotPrecheck false in
local notation "W₀" => BoundaryCoordinates (Module.finrank ℝ (trineArcBrane false).modelSpace)
local notation "Hₛ" => 𝓘(ℝ, ℝ × ℝ)
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hω u))

local instance : IsManifold (B false).model ∞ (B false).carrier :=
  trineArcBrane_isManifold false
local instance : IsManifold (B true).model ∞ (B true).carrier :=
  trineArcBrane_isManifold true
local instance : (B false).model.Boundaryless := trineArcBrane_boundaryless false
local instance : (B true).model.Boundaryless := trineArcBrane_boundaryless true

/-- One positive interval of all-orders decay rates works for every actual
strip with the explicit first-sphere height, uniformly over all compatible
structures that remain round near the four constant chord points. -/
theorem exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ γ > (0 : ℝ), ∀ (D : StripData trineProductForm),
      (∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x) →
      (∀ b : Bool × Bool,
        ∃ U : Set TrineProduct, IsOpen U ∧ globalArcEndPoint b.1 b.2 ∈ U ∧
          ∀ t ∈ T, ∀ x ∈ U, ∀ w : TangentSpace I₃ x,
            D.complexStructure.tangentEndomorphism (t, x) w = J₀ x w) →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output) (rate : ℝ), 0 < rate → rate < γ →
          NativeInterface.ExponentialChordAsymptotics D u rate := by
  obtain ⟨γ, hγ, hC1⟩ := exists_trineHeight_uniform_C1 ε hε hπ
  refine ⟨γ, hγ, fun D hH hround input output u rate hr hrg ↦ ?_⟩
  let j₀ := (B false).embedding
  let j₁ := chordFlow D 1 0 ∘ (B true).embedding
  have hj₀ := trineArcBrane_lagrangian false
  have hj₁ := chordFlowReverse_lagrangianEmbedding D hω (trineArcBrane_lagrangian true) 1
  have h₀ : range j₀ = globalTrine := trineArcBrane_support false
  have h₁ : range (B true).embedding = globalEquators := trineArcBrane_support true
  have h₁' : range j₁ = chordFlow D 0 1 ⁻¹' globalEquators := by
    rw [chordFlowReverse_range D hω, h₁]
  let u' := chordFlowStraightenedStrip hω u
  have hlo (s : ℝ) : (v u) (s, 0) ∈ range j₀ := by
    rw [h₀]
    simpa [stripMap, chordParameter] using u'.atLower (stripParameter s)
  have hup (s : ℝ) : (v u) (s, 1) ∈ range j₁ := by
    rw [h₁']
    simpa [stripMap, chordParameter] using u'.atUpper (stripParameter s)
  have hus : ContMDiffOn Hₛ I₃ ∞ (v u) S := by
    rw [← closedStrip_eq_stripProduct]
    exact u'.smooth
  apply exponentialChordAsymptotics_of_chordFlow_coordinates (W := W₀) hω u rate hr
  intro out
  let g : HamiltonianChord D globalTrine globalEquators := if out then output else input
  obtain ⟨b, hb⟩ := (prescribedHeightChord_bijective D ε hH hε hπ).surjective g
  have hEnd : g.val chordStart = globalArcEndPoint b.1 b.2 :=
    congrArg (fun c : HamiltonianChord D globalTrine globalEquators ↦ c.val chordStart) hb.symm
  obtain ⟨ψ, hx, hz, hdec⟩ := hC1 b out
  obtain ⟨C, hC, hnear⟩ := hdec D hH hround input output u hEnd rate hr hrg
  have hx' : g.val chordStart ∈ ψ.source := hEnd.symm ▸ hx
  have hz' : ψ (g.val chordStart) = 0 := by rw [hEnd]; exact hz
  have hcr := prescribedHeight_round_tail_cr D ε hH hε hπ hround u out
  obtain ⟨a, ha⟩ : g.val chordStart ∈ range j₀ := h₀.symm ▸ g.property.1
  obtain ⟨c, hc⟩ : g.val chordFinish ∈ range (B true).embedding :=
    h₁.symm ▸ g.property.2.1
  have hjc : j₁ c = g.val chordStart := by
    change chordFlow D 1 0 ((B true).embedding c) = _
    rw [hc, ← chord_eq_flow D ambientForm_nondegenerate g chordFinish,
      show (chordFinish : ℝ) = 1 from rfl, chordFlow_trans D ambientForm_nondegenerate,
      chordFlow_self]
  have hlim := chordFlowStraightened_tendsto_end hω u out
  refine ⟨ψ, hx', hz', fun k ↦ ?_⟩
  obtain ⟨Cₖ, hCₖ, hjet⟩ := exists_autonomous_tail_allOrders_exp ambientForm_nondegenerate
    triangleProductStructure_compatible.tames hj₀ hj₁ ha hjc hx' hz' hus out hlim hcr
    hlo hup hr hC.le (hnear.mono fun _ hs t ht ↦ (hs t ht).2) k
  obtain ⟨R, hR, hjet'⟩ := tail_eventually_exists out hjet
  exact ⟨Cₖ, R, hCₖ, hR, fun s t ht hs ↦ hjet' s (by cases out <;> exact hs) t ht⟩

/-- The literal round height datum satisfies native all-orders chord decay
for every actual strip, at every rate in one common positive interval. -/
theorem exists_heightData_uniform_nativeAsymptotics
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ γ > (0 : ℝ), ∀ (input output : HamiltonianChord (heightData ε) globalTrine globalEquators)
      (u : Strip (heightData ε) input output) (rate : ℝ), 0 < rate → rate < γ →
        NativeInterface.ExponentialChordAsymptotics (heightData ε) u rate := by
  obtain ⟨γ, hγ, h⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  refine ⟨γ, hγ, h (heightData ε) (heightData_hamiltonian ε) ?_⟩
  intro b
  exact ⟨univ, isOpen_univ, mem_univ _, fun t _ x _ w ↦ heightData_structure ε t x w⟩

end JainFirst.Pairwise.TrineAmbient
