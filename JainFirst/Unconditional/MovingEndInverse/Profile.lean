module

public import JainFirst.Unconditional.MovingEndInverse.Density
public import JainFirst.Unconditional.ContinuationChordMatching.Complete
import all JainFirst.Unconditional.ContinuationRemovable.CylindricalLimitInputCore

/-! Supply the original finite-puncture input and read the energy and compact
convergence of the same completed level, without changing its centre. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology TauCeti

namespace JainFirst.Unconditional.MovingEndInverse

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
  {low : ℕ → ChordInterval → Set M} {U : Set M} {x y : ℕ → C(ChordInterval, M)}

variable (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n))
  {K : Set M} {δ B : ℝ} {σ : ℕ → ℕ} {a : ℕ → ℝ}
  {D' : ContinuationData form} {l : ChordInterval → Set M} {Z : Finset R2} {v : R2 → M}

def SameStructure (D : ℕ → ContinuationData form) (σ : ℕ → ℕ) (a : ℕ → ℝ)
    (D' : ContinuationData form) : Prop :=
  ∀ q : R2, ∀ᶠ n in atTop, ∀ p,
    (D (σ n)).complexStructure.tangentEndomorphism (q+(a n,0),p) =
      D'.complexStructure.tangentEndomorphism (q,p)

theorem profile_input [FiniteDimensional ℝ E]
    (hK : IsCompact K) (hB : ∀ n, (u n).energy ≤ B)
    (h : Profile u K δ B σ a D' (l ∘ stripParameter) Z v)
    (hJ : SameStructure D σ a D') :
    NativePunctureRemovalInput D' (l ∘ stripParameter) (fun _ ↦ U) K Z v := by
  have hint := (moving_energy_off_finsets
    (D := D ∘ σ) (lower := low ∘ σ) (upper := fun _ _ ↦ U) (input := x ∘ σ) (output := y ∘ σ)
    (fun n ↦ u (σ n)) (fun _ : Unit ↦ a)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim) (fun _ ↦ Z)
    (e := fun _ ↦ continuationLimitDensity D' v)
    (fun _ q hq ↦ moving_density u h hq (hJ q)) (Eventually.of_forall fun n ↦ hB (σ n))).1 ()
  rw [← localContinuationDensity_eq_native_limit] at hint
  obtain ⟨hc,hm,_,⟨hs,_⟩,he,h₀,h₁⟩ := h
  refine ⟨hc.1,hK,hs,fun q hq ↦ localContinuationEquation_of_complexLinear (he q hq),
    fun s hz ↦ h₀ (s,0) ⟨?_,hz⟩ rfl,fun s hz ↦ h₁ (s,1) ⟨?_,hz⟩ rfl,hm,hint⟩
  · exact left_mem_Icc.mpr zero_le_one
  exact right_mem_Icc.mpr zero_le_one

def Seen (σ : ℕ → ℕ) (a : ℕ → ℝ) (Z : Finset R2)
    {A : ContinuationData form} {L H' : ChordInterval → Set M}
    {i o : C(ChordInterval,M)} (w : ContinuationStrip A L H' i o) : Prop :=
  TendstoLocallyUniformlyOn (maps u σ a) (stripMap w.map) atTop (closedStrip \ (Z : Set R2)) ∧
  ∀ q ∈ openStrip \ (Z : Set R2),
    Tendsto (fun n ↦ continuationDensity (D (σ n)) (u (σ n)).map (q+(a n,0)))
      atTop (𝓝 (continuationDensity A w.map q))

theorem seen_of_filling [FiniteDimensional ℝ E]
    (h : Profile u K δ B σ a D' (l ∘ stripParameter) Z v)
    (hJ : SameStructure D σ a D')
    {i o : C(ChordInterval,M)} (w : ContinuationStrip D' l (fun _ ↦ U) i o)
    (hw : EqOn (stripMap w.map) v (closedStrip \ (Z : Set R2))) :
    Seen u σ a Z w := by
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
  exact moving_density u h hq (hJ q)

end JainFirst.Unconditional.MovingEndInverse
