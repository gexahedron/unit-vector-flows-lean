module

public import JainFirst.Pairwise.MixedStageEndDecay
public import JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Sobolev
import all JainFirst.Pairwise.StageBraneGeometry

/-!
# One actual uniform weighted decay interval for mixed stages

Clip each chord's native coercive end gap by the proven common all-jet
rate, then take a strictly smaller positive weight over the finite union
of actual stage chords of the same selected Hamiltonian.
-/

public noncomputable section

open MeasureTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic Dt)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "Data" a:max => mixedStageRoundData a
local notation "Ch" a:max stage:max => mixedStageChord G (Data a) stage

/-- The selected height Hamiltonian realizes both genuine native spectral gaps
and the all-orders decay acceptance for every actual strip on every stage. -/
theorem exists_mixedStage_chordDecayAcceptance :
    ∃ a : Dt → Vec3, let D := Data a
      ∃ δ > 0, ∃ gap : ∀ stage : Finset E, Ch a stage → ℝ,
        (∀ stage (g : Ch a stage), NativeInterface.AdmissibleWeight δ (gap stage g) ∧
          EndSpectralRealization D B₀ (nativeStageBrane stage) (chordFlow D 0) g (gap stage g)) ∧
        ∀ stage (input output : Ch a stage),
          ChordDecayAcceptance D input output δ (min (gap stage input) (gap stage output)) := by
  classical
  obtain ⟨a, hnd, hfinite⟩ :=
    exists_mixedStage_nondegenerate_finite_chords G φ (roundReferenceStripData Dt)
  let D := Data a
  obtain ⟨γ, hγ, hdec⟩ := exists_mixedStage_uniformChordAsymptotics G φ a hnd hfinite
  have hSpec (stage : Finset E) (g : Ch a stage) :
      ∃ q, EndSpectralRealization D B₀ (nativeStageBrane stage) (chordFlow D 0) g q :=
    exists_endSpectralRealization_chordFlow D hω B₀ (nativeStageBrane stage)
      (graphBranes_support G φ Floer.V2.Label.vertex) (nativeStageBrane_support stage) (hnd stage) g
  choose q hq using hSpec
  let gap (stage : Finset E) (g : Ch a stage) := min (q stage g) γ
  have hreal (stage : Finset E) (g : Ch a stage) : 0 < gap stage g ∧
      EndSpectralRealization D B₀ (nativeStageBrane stage) (chordFlow D 0) g (gap stage g) := by
    obtain ⟨h₀, frame, J, L₀, L₁, h₁, h₂, h₃, h₄, h₅⟩ := hq stage g
    have hpos : 0 < gap stage g := lt_min h₅.1 hγ
    refine ⟨hpos, h₀, frame, J, L₀, L₁, h₁, h₂, h₃, h₄, hpos, ?_⟩
    intro b hb hL₀ hL₁
    refine (mul_le_mul_of_nonneg_right ?_ (setIntegral_nonneg measurableSet_Icc
      (fun t _ ↦ sq_nonneg ‖b t‖))).trans (h₅.2 b hb hL₀ hL₁)
    exact pow_le_pow_left₀ hpos.le (min_le_left _ _) 2
  let : ∀ stage : Finset E, Finite (Ch a stage) := hfinite
  let : ∀ stage : Finset E, Fintype (Ch a stage) := fun _ ↦ Fintype.ofFinite _
  let Q := Σ stage : Finset E, Ch a stage
  let : Fintype Q := inferInstance
  let rates (w : Q) := gap w.1 w.2
  refine ⟨a, ?_⟩
  by_cases h : (Finset.univ : Finset Q).Nonempty
  · let m := Finset.univ.inf' h rates
    have hm : 0 < m := (Finset.lt_inf'_iff h).2 fun w _ ↦ (hreal w.1 w.2).1
    have hb (stage : Finset E) (g : Ch a stage) : m / 2 < gap stage g :=
      (half_lt_self hm).trans_le (Finset.inf'_le rates (Finset.mem_univ (⟨stage, g⟩ : Q)))
    refine ⟨m / 2, half_pos hm, gap, (fun stage g ↦ ⟨⟨half_pos hm, hb stage g⟩, (hreal stage g).2⟩), ?_⟩
    intro stage i o
    refine ⟨⟨half_pos hm, lt_min (hb stage i) (hb stage o)⟩, fun rate hlo hhi u ↦ ?_⟩
    apply hdec stage i o u rate ((half_pos hm).trans hlo)
    exact hhi.trans_le ((min_le_left _ _).trans (min_le_right (q stage i) γ))
  · refine ⟨1, one_pos, gap, (fun stage g ↦ (h ⟨⟨stage, g⟩, Finset.mem_univ _⟩).elim), ?_⟩
    exact fun stage g ↦ (h ⟨⟨stage, g⟩, Finset.mem_univ _⟩).elim

end JainFirst.Pairwise
