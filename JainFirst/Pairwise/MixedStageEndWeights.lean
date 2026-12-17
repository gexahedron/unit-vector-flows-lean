module

public import JainFirst.Pairwise.StageBraneGeometry
public import JainFirst.Pairwise.SimultaneousHamiltonianImage
public import JainFirst.Floer.V4.PairExistence.PairEndpointAdapter
public import JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Sobolev

/-!
# Common spectral weights for the actual intermediate stages

The lower brane is the graph's trine product; the upper brane for a finite
edge set is the actual product of antidiagonals and equators. The same
height Hamiltonian works against all these upper supports. Its finite
native chord carriers supply one positive admissible weight.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Mₛ" => (D → UnitSphere)
local notation "Eₛ" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" => graphBranes G φ Floer.V2.Label.vertex

/-- Native temporal chords for the two literal supports at a stage. -/
abbrev mixedStageChord (P : StripData σ) (s : Finset E) :=
  HamiltonianChord P G.vertexConstraint (edgeStage s)

private theorem mixedStage_complementary_dimensions (s : Finset E) :
    Module.finrank ℝ (B).modelSpace + Module.finrank ℝ (nativeStageBrane s).modelSpace =
      Module.finrank ℝ Eₛ := by
  have h₀ := decoratedBraneParam_half_dimension G φ Floer.V2.Label.vertex
  have h₁ := nativeStage_half_dimension s
  change 2 * Module.finrank ℝ (B).modelSpace = Module.finrank ℝ Eₛ at h₀
  change 2 * Module.finrank ℝ (nativeStageBrane s).modelSpace = Module.finrank ℝ Eₛ at h₁
  omega

/-- One actual Hamiltonian selects all stage pairs at once. In particular
this applies to each proper intermediate stage, not just the two extreme
graph labels. Both nondegeneracy and finiteness concern the actual chords. -/
theorem exists_mixedStage_nondegenerate_finite_chords (reference : StripData σ) :
    ∃ a : D → Vec3, let P := sphereHeightStripData reference a
      (∀ s : Finset E, NondegeneratePair
        (I₀ := (B).model) (I₁ := (nativeStageBrane s).model)
        P (hσ).isNondegenerate (B).embedding (nativeStageBrane s).embedding (chordFlow P 0)) ∧
      ∀ s : Finset E, Finite (mixedStageChord G P s) := by
  let I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
  have hdim (s : Finset E) :
      Module.finrank ℝ (V → Fin 3 → ℝ) +
        Module.finrank ℝ ((s → EuclideanSpace ℝ (Fin 2)) ×
          (StageEquatorDart s → EuclideanSpace ℝ (Fin 1))) = Module.finrank ℝ Eₛ :=
    mixedStage_complementary_dimensions G φ s
  obtain ⟨a, hEnd, hfinite⟩ :=
    exists_sphereHeight_simultaneous_finite_chords (ι := Finset E) (IA := I₀)
      nativeStageModel reference (vertexBraneParam G φ) nativeStageParam
      (contMDiff_vertexBraneParam G φ) contMDiff_nativeStageParam hdim
  refine ⟨a, ?_, ?_⟩
  · intro s
    exact nondegeneratePair_chordFlow _ (hσ).isNondegenerate
      (B).embedding (nativeStageBrane s).embedding
      (graphLagrangianObligation G φ Floer.V2.Label.vertex)
      (nativeStageParam_isLagrangianEmbedding s)
      (mixedStage_complementary_dimensions G φ s).symm (hEnd s)
  · intro s
    change Finite (HamiltonianChord (sphereHeightStripData reference a)
      G.vertexConstraint (edgeStage s))
    rw [← range_vertexBraneParam G φ, ← range_nativeStageParam s]
    exact hfinite s

/-- Finite nondegenerate stage chords for an already selected datum admit
one weight, without changing its Hamiltonian or complex structure. -/
theorem mixedStage_uniform_spectralWeight_of_nondegenerate (P : StripData σ)
    (hnd : ∀ s : Finset E, NondegeneratePair
      (I₀ := (B).model) (I₁ := (nativeStageBrane s).model)
      P (hσ).isNondegenerate (B).embedding (nativeStageBrane s).embedding (chordFlow P 0))
    (hfinite : ∀ s : Finset E, Finite (mixedStageChord G P s)) :
    ∃ δ > 0, ∃ gap : ∀ s : Finset E, mixedStageChord G P s → ℝ,
      ∀ s g, NativeInterface.AdmissibleWeight δ (gap s g) ∧
        EndSpectralRealization P B (nativeStageBrane s) (chordFlow P 0) g (gap s g) := by
  classical
  have hSpectral (s : Finset E) (g : mixedStageChord G P s) :
      ∃ gap, EndSpectralRealization P B (nativeStageBrane s) (chordFlow P 0) g gap :=
    exists_endSpectralRealization_chordFlow P (hσ).isNondegenerate B (nativeStageBrane s)
      (graphBranes_support G φ Floer.V2.Label.vertex) (nativeStageBrane_support s) (hnd s) g
  choose gap hreal using hSpectral
  have hpos (s : Finset E) (g : mixedStageChord G P s) : 0 < gap s g := by
    obtain ⟨-, _, _, _, _, -, -, -, -, h⟩ := hreal s g
    exact h.1
  let Chords := Σ s : Finset E, mixedStageChord G P s
  let : ∀ s : Finset E, Finite (mixedStageChord G P s) := hfinite
  let : ∀ s : Finset E, Fintype (mixedStageChord G P s) := fun _ ↦ Fintype.ofFinite _
  let : Fintype Chords := inferInstance
  let gaps (g : Chords) : ℝ := gap g.1 g.2
  by_cases h : (Finset.univ : Finset Chords).Nonempty
  · let m := Finset.univ.inf' h gaps
    have hm : 0 < m := (Finset.lt_inf'_iff h).2 fun q _ ↦ hpos q.1 q.2
    refine ⟨m / 2, half_pos hm, gap, fun s g ↦ ⟨⟨half_pos hm, ?_⟩, hreal s g⟩⟩
    exact (half_lt_self hm).trans_le
      (Finset.inf'_le gaps (Finset.mem_univ (⟨s, g⟩ : Chords)))
  · refine ⟨1, by norm_num, gap, fun s g ↦ ?_⟩
    exact (h ⟨⟨s, g⟩, Finset.mem_univ _⟩).elim

/-- For the very same selected datum there is one admissible weight and a
spectral realization in the actual differential of the flow at every chord
of every intermediate stage. The weight is obtained from the finite union
of the native chord carriers, not postulated separately at each end. -/
theorem exists_mixedStage_uniform_spectralWeight (reference : StripData σ) :
    ∃ a : D → Vec3, let P := sphereHeightStripData reference a
      (∀ s : Finset E, NondegeneratePair
        (I₀ := (B).model) (I₁ := (nativeStageBrane s).model)
        P (hσ).isNondegenerate (B).embedding (nativeStageBrane s).embedding
          (chordFlow P 0)) ∧
      (∀ s : Finset E, Finite (mixedStageChord G P s)) ∧
      ∃ δ > 0, ∃ gap : ∀ s : Finset E, mixedStageChord G P s → ℝ,
        ∀ s g, NativeInterface.AdmissibleWeight δ (gap s g) ∧
          EndSpectralRealization P B (nativeStageBrane s) (chordFlow P 0) g (gap s g) := by
  obtain ⟨a, hnd, hfinite⟩ := exists_mixedStage_nondegenerate_finite_chords G φ reference
  refine ⟨a, hnd, hfinite, ?_⟩
  exact mixedStage_uniform_spectralWeight_of_nondegenerate G φ
    (sphereHeightStripData reference a) hnd hfinite

end JainFirst.Pairwise
