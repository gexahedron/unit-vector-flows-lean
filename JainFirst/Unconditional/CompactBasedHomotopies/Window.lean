module
public import JainFirst.Unconditional.MovingEndInverse.Profile
public import JainFirst.Validation.OriginalCompactFiniteHeldProfileRemoval
import all JainFirst.Validation.OriginalCompactFiniteHeldProfileEnergy

public import JainFirst.Unconditional.MovingEndInverse.Density
public import JainFirst.Unconditional.ContinuationChordMatching.Complete
import all JainFirst.Unconditional.ContinuationRemovable.CylindricalLimitInputCore

/-! Physical readings at a varying compact profile, including the two separating clocks. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology TauCeti

namespace JainFirst.Unconditional.CompactBasedHomotopies

open MovingEndInverse CompactHomotopyEquationPassage

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  ContinuationChordEnds MovingHomotopyLevels ContinuationRemovable ContinuationChordMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {L : Set M} {U : Set M} {x y : ℕ → C(ChordInterval, M)}

variable (u : ∀ n, ContinuationStrip (D n) (fun _ ↦ L) (fun _ ↦ U) (x n) (y n))
  {K : Set M} {δ B : ℝ} {σ : ℕ → ℕ} {a : ℕ → ℝ}
  {D' : ContinuationData form} {Z : Finset R2} {v : R2 → M}

theorem varying_input [FiniteDimensional ℝ E] (hω : form.IsNondegenerate)
    (hK : IsCompact K) (hB : ∀ n, (u n).energy ≤ B)
    (h : Profile (D := D) (low := fun _ _ ↦ L) (x := x) (y := y) (U := U) u K δ B σ a D' (fun _ ↦ L) Z v)
    (hJ : CoefficientLimit (D ∘ σ) a D') :
    NativePunctureRemovalInput D' (fun _ ↦ L) (fun _ ↦ U) K Z v := by
  have hint := (moving_energy_off_finsets
    (D := D ∘ σ) (lower := fun _ _ ↦ L) (upper := fun _ _ ↦ U) (input := x ∘ σ) (output := y ∘ σ)
    (fun n ↦ u (σ n)) (fun _ : Unit ↦ a)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim) (fun _ ↦ Z)
    (e := fun _ ↦ continuationLimitDensity D' v)
    (fun _ q hq ↦ held_profile_density_point hω (D := D) (low := L)
      (high := U) (x := x) (y := y) u h hJ q hq.1 hq.2) (Eventually.of_forall fun n ↦ hB (σ n))).1 ()
  rw [← localContinuationDensity_eq_native_limit] at hint
  obtain ⟨hc,hm,_,⟨hs,_⟩,he,h₀,h₁⟩ := h
  refine ⟨hc.1,hK,hs,fun q hq ↦ localContinuationEquation_of_complexLinear (he q hq),
    fun s hz ↦ h₀ (s,0) ⟨?_,hz⟩ rfl,fun s hz ↦ h₁ (s,1) ⟨?_,hz⟩ rfl,hm,hint⟩
  · exact left_mem_Icc.mpr zero_le_one
  exact right_mem_Icc.mpr zero_le_one

theorem varying_seen [FiniteDimensional ℝ E] (hω : form.IsNondegenerate)
    (h : Profile (D := D) (low := fun _ _ ↦ L) (x := x) (y := y) (U := U) u K δ B σ a D' (fun _ ↦ L) Z v)
    (hJ : CoefficientLimit (D ∘ σ) a D')
    {i o : C(ChordInterval,M)} (w : ContinuationStrip D' (fun _ ↦ L) (fun _ ↦ U) i o)
    (hw : EqOn (stripMap w.map) v (closedStrip \ (Z : Set R2))) :
    Seen (D := D) (low := fun _ _ ↦ L) (x := x) (y := y) (U := U) u σ a Z w := by
  refine ⟨h.2.2.1.congr_right (fun _ hz ↦ (hw hz).symm),?_⟩
  intro q hq
  have hn : stripMap w.map =ᶠ[𝓝 q] v := by
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hq.1,
      Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hq.2] with z hz hz'
    exact hw ⟨Ioo_subset_Icc_self hz,hz'⟩
  have he : continuationDensity D' w.map q = continuationLimitDensity D' v q := by
    rw [continuationDensity_eq_continuationRawDensity,continuationRawDensity_eq,
      continuationLimitDensity_eq_native]
    have hd : (mfderiv IR I (stripMap w.map) q : R2 →L[ℝ] E) = mfderiv IR I v q :=
      hn.mfderiv_eq
    let g (p : M) (d : R2 →L[ℝ] E) := form.eval₂ p (d (1,0))
      ((show TangentSpace I p from d (0,1)) - form.hamiltonianVectorField (fun x ↦ D'.hamiltonian (q,x)) p)
    exact congrArg₂ g hn.eq_of_nhds hd
  rw [he]
  exact held_profile_density_point hω (D := D) (low := L)
    (high := U) (x := x) (y := y) u h hJ q hq.1 hq.2


end JainFirst.Unconditional.CompactBasedHomotopies
