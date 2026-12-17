module

public import JainFirst.Pairwise.MixedStageNormalizedEndC1
public import JainFirst.Floer.V4.PairExistence.ChordFlowTailCR
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.V2.Ends
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow

/-!
# Fixed-height proper-stage ends with a variable compatible structure

The reference height retains the literal chords, local transverse models and
weight interval. The structure can differ from the round structure away
from open neighbourhoods of the actual chord graphs.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "J₀" => potentialProductStructure D
local notation "Width" => Icc (0 : ℝ) 1
local notation "ND" A:max stage:max => NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
  A hω (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow A 0)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The selected structure is round only on open neighbourhoods of the full
actual chord graphs in the time–target product. -/
@[expose] def MixedStageCompatibleCoreRoundEnds (A : StripData σ) (stage : Finset E) : Prop :=
  ∀ g : mixedStageChord G A stage, ∃ U : Set (ℝ × P), IsOpen U ∧
    (∀ t ∈ Width, (t, g.val (chordParameter t)) ∈ U) ∧
    ∀ z ∈ U, A.complexStructure.tangentEndomorphism z = (J₀).toEndomorphism z.2

omit [DecidableEq E] in
/-- Keeping the Hamiltonian retains the entire original height flow. -/
theorem mixedStageCompatibleCore_chordFlow_eq (axes : D → Vec3) {A : StripData σ}
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian) :
    chordFlow A = chordFlow (mixedStageRoundData axes) := by
  funext s t x
  unfold chordFlow chordVectorField
  rw [hH]

omit [DecidableEq E] in
/-- The actual selected field, also away from the end neighbourhoods. -/
theorem mixedStageCompatibleCore_chordVectorField (axes : D → Vec3) {A : StripData σ}
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian) :
    chordVectorField A = fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight axes) := by
  calc
    _ = chordVectorField (mixedStageRoundData axes) := by
      funext t x
      unfold chordVectorField
      rw [hH]
    _ = _ := rfl

omit [Fintype V] [DecidableEq E] in
private theorem mixedStageCompatibleCore_chord_eq_aux (A B : StripData σ)
    (h : A.hamiltonian = B.hamiltonian) (L₀ L₁ : Set P) :
    HamiltonianChord A L₀ L₁ = HamiltonianChord B L₀ L₁ := by
  cases A
  cases B
  cases h
  rfl

omit [Fintype V] [DecidableEq E] in
/-- The entire chord carrier is unchanged, not merely its endpoint set. -/
theorem mixedStageCompatibleCore_chord_eq (axes : D → Vec3) {A : StripData σ}
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian) (stage : Finset E) :
    mixedStageChord G A stage = mixedStageChord G (mixedStageRoundData axes) stage :=
  mixedStageCompatibleCore_chord_eq_aux A (mixedStageRoundData axes) hH _ _

/-- Transversality belongs to the actual endpoint flow, so no hypothesis
about the core structure is needed to transfer it. -/
theorem mixedStageCompatibleCore_nondegenerate (axes : D → Vec3) {A : StripData σ}
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian) (stage : Finset E)
    (hnd : ND (mixedStageRoundData axes) stage) : ND A stage := by
  refine ⟨hnd.1, hnd.2.1, ?_, ?_⟩
  · rw [mixedStageCompatibleCore_chordFlow_eq axes hH]
    unfold HamiltonianFlow
    rw [hH]
    exact hnd.2.2.1
  · rw [mixedStageCompatibleCore_chordFlow_eq axes hH]
    exact hnd.2.2.2

/-- A common positive inverse interval is chosen from the finite reference
chords before varying the core. The supplied end chart straightens the
literal sides for the new datum's flow, not a new reference pair. -/
theorem exists_mixedStageCompatibleCore_uniform_endModels (axes : D → Vec3)
    (hnd : ∀ stage : Finset E, ND (mixedStageRoundData axes) stage)
    (hfinite : ∀ stage : Finset E, Finite (mixedStageChord G (mixedStageRoundData axes) stage)) :
    ∃ ε > (0 : ℝ), ∀ (A : StripData σ),
      A.hamiltonian = (mixedStageRoundData axes).hamiltonian →
      ∀ (stage : Finset E) (g : mixedStageChord G A stage),
        ∃ (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞)
          (_ : g.val chordStart ∈ ψ.source) (c : StripTransverseModel Fibre),
          ψ (g.val chordStart) = 0 ∧
          ψ.toOpenPartialHomeomorph.IsImage G.vertexConstraint c.lowerPlane ∧
          ψ.toOpenPartialHomeomorph.IsImage (chordFlow A 0 1 ⁻¹' edgeStage stage) c.upperPlane ∧
          (J₀).chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0 ∧
          ∀ δ : ℝ, |δ| < ε → (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible := by
  obtain ⟨ε, hε, _, _, hModels⟩ := exists_mixedStage_uniform_normalizedEndC1 G φ axes hnd hfinite
  refine ⟨ε, hε, fun A hH stage g ↦ ?_⟩
  let g₀ : mixedStageChord G (mixedStageRoundData axes) stage :=
    ⟨g.val, by
      obtain ⟨h₀, h₁, hs, hv⟩ := g.property
      refine ⟨h₀, h₁, hs, fun t ht ↦ ?_⟩
      simpa only [hH] using hv t ht⟩
  obtain ⟨ψ, hx, c, hzero, _, hl, hu, hJ, hInv, _⟩ := hModels stage g₀
  refine ⟨ψ, hx, c, hzero, hl, ?_, hJ, hInv⟩
  rw [mixedStageCompatibleCore_chordFlow_eq axes hH]
  exact hu

end JainFirst.Pairwise
