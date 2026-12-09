module

public import JainFirst.Unconditional.NativeLimitUniqueness.Density
public import JainFirst.StableExtraction2Accounting
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling

/-!
# Every competing strip is paid for by the same native energy

Separated translated compact windows are disjoint in the original source.
Consequently all complete strip profiles share the one geometric energy
budget. If one finite chain already exhausts that budget, a further
nonstationary reading must meet one of its centres along a subsequence.
The source sequence, full chord paths and physical masses stay unchanged.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open Floer StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}

/-- The same compact interior windows at sufficiently separated real centres
are disjoint in the original complex source. -/
theorem interiorMassWindow_disjoint {a b : ℝ} (k : ℕ)
    (h : 2 * ((k : ℝ) + 1) < |a - b|) :
    Disjoint (affineFootprint (a : ℂ) 1 (interiorMassWindow k))
      (affineFootprint (b : ℂ) 1 (interiorMassWindow k)) := by
  apply Set.disjoint_left.2
  rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
  have he := congrArg Complex.re (hxz.trans hyz.symm)
  simp only [one_smul,Complex.add_re,Complex.ofReal_re] at he
  have hxl : -((k : ℝ) + 1) ≤ x.re := hx.1.1
  have hxr : x.re ≤ (k : ℝ) + 1 := hx.2.1
  have hyl : -((k : ℝ) + 1) ≤ y.re := hy.1.1
  have hyr : y.re ≤ (k : ℝ) + 1 := hy.2.1
  have hb : |a - b| ≤ 2 * ((k : ℝ) + 1) := abs_le.2 ⟨by linarith,by linarith⟩
  exact h.not_ge hb

/-- Every finite separated family of actual strip readings shares the same
original total energy. This is derived from compact physical masses and does
not assume another extraction theorem or a second stable energy identity. -/
theorem sum_reading_energies_le
    (hMass : CompactMassReadback A L₀ L₁)
    {ι : Type} [Fintype ι]
    {input output : HamiltonianChord A L₀ L₁}
    (w : ℕ → Strip A input output)
    (p q : ι → HamiltonianChord A L₀ L₁) (v : ∀ i, Strip A (p i) (q i))
    (c : ι → ℕ → ℝ)
    (hSep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop)
    (hConv : ∀ i, ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (c i n,0)))
        (stripMap (v i).map) atTop K)
    {energy : ℝ} (hEnergy : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 energy)) :
    (∑ i, (v i).energy) ≤ energy := by
  classical
  have hKS (k : ℕ) : interiorMassWindow k ⊆ complexStrip :=
    fun _ hz ↦ Ioo_subset_Icc_self (interiorMassWindow_subset k hz)
  have hm (i : ι) (k : ℕ) := translated_compactMass_tendsto hMass w (v i) (c i)
    (hConv i) (interiorMassWindow_compact k) (hKS k)
  have hk (k : ℕ) : (∑ i, ∫ z in interiorMassWindow k, (v i).complexDensity z) ≤ energy := by
    have hd : ∀ᶠ n in atTop, Pairwise
        (Disjoint on fun i ↦ affineFootprint (c i n : ℂ) 1 (interiorMassWindow k)) := by
      refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h ↦ (h hij).elim
      exact ((hSep i j hij).eventually
        (eventually_gt_atTop (2 * ((k : ℝ) + 1)))).mono
        fun n hn _ ↦ interiorMassWindow_disjoint k hn
    apply le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun i _ ↦ hm i k) hEnergy
    filter_upwards [hd] with n hn
    have hb := StableExtraction.sum_setIntegral_le_total_of_disjoint
      (D := univ) MeasurableSet.univ (w n).integrable_complexDensity.integrableOn
      (fun z _ ↦ (w n).complexDensity_nonneg z)
      (fun i ↦ measurableSet_affineFootprint (interiorMassWindow_compact k) (c i n : ℂ) 1)
      (fun _ ↦ subset_univ _) hn
    simpa only [setIntegral_univ,(w n).integral_complexDensity] using hb
  exact le_of_tendsto (tendsto_finsetSum _ fun i _ ↦ tendsto_interiorMassWindow (v i))
    (Eventually.of_forall hk)

/-- A nonstationary competing reading cannot escape every component of a
chain which already exhausts the original energy. It has a bounded relative
centre infinitely often, so a single physical comparison subsequence exists. -/
theorem exists_frequently_bounded_centre
    (hMass : CompactMassReadback A L₀ L₁)
    {ι : Type} [Fintype ι]
    {input output input' output' : HamiltonianChord A L₀ L₁}
    (w : ℕ → Strip A input output)
    (p q : ι → HamiltonianChord A L₀ L₁) (v : ∀ i, Strip A (p i) (q i))
    (c : ι → ℕ → ℝ)
    (hSep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop)
    (hConv : ∀ i, ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (c i n,0)))
        (stripMap (v i).map) atTop K)
    (hEnergy : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (∑ i, (v i).energy)))
    (u : Strip A input' output') (b : ℕ → ℝ) (hu : u.Nonstationary)
    (hB : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (b n,0)))
        (stripMap u.map) atTop K) :
    ∃ (i : ι) (R : ℝ), ∃ᶠ n in atTop, |b n - c i n| ≤ R := by
  classical
  by_contra hMatch
  have hEscape (i : ι) : Tendsto (fun n ↦ |b n - c i n|) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro R
    exact (not_frequently.1 (fun hf ↦ hMatch ⟨i,R,hf⟩)).mono
      fun n hn ↦ (lt_of_not_ge hn).le
  let pAll : Option ι → HamiltonianChord A L₀ L₁ := fun i ↦
    match i with | none => input' | some j => p j
  let qAll : Option ι → HamiltonianChord A L₀ L₁ := fun i ↦
    match i with | none => output' | some j => q j
  let vAll : (i : Option ι) → Strip A (pAll i) (qAll i) := fun i ↦
    match i with | none => u | some j => v j
  let cAll : Option ι → ℕ → ℝ := fun i ↦
    match i with | none => b | some j => c j
  have hSepAll (i j : Option ι) (hij : i ≠ j) :
      Tendsto (fun n ↦ |cAll i n - cAll j n|) atTop atTop := by
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact hEscape j
    | some i =>
      cases j with
      | none => simpa only [cAll,abs_sub_comm] using hEscape i
      | some j => exact hSep i j (fun h ↦ hij (congrArg some h))
  have hConvAll (i : Option ι) : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (cAll i n,0)))
        (stripMap (vAll i).map) atTop K := by
    cases i with
    | none => exact hB
    | some i => exact hConv i
  have hBudget := sum_reading_energies_le hMass w pAll qAll vAll cAll hSepAll hConvAll hEnergy
  simp only [Fintype.sum_option,vAll] at hBudget
  have hp := u.energy_pos_of_nonstationary_hamiltonian hu
  linarith

end JainFirst.Unconditional.NativeLimitUniqueness
