module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassNative
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassPaidTests
import all JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinement

/-! All actual clean native ghost-lens values coexist on one common
strict refinement. The proof retains the original selection by literal
composition, and does not extract a separate sequence for each edge. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod IR I
local notation "L" => Complex.equivRealProdCLM
local notation "aff" => StableExtraction.planeRescale

/-- The actual finite old holes cannot obstruct all fixed positive inner
or outer ray samples. The zero point itself is not used. -/
theorem finite_old_lens_clean_positive_real_rays (F : Finset ℂ) :
    ∃ r > 0, ∃ R : ℝ, 0 < R ∧
      (∀ t ∈ Ioo (0 : ℝ) r, (t : ℂ) ∉ F) ∧
      (∀ t ≥ R, (t : ℂ) ∉ F) := by
  have hF0 : (0 : ℂ) ∉ F.erase 0 := Finset.notMem_erase _ _
  obtain ⟨r,hr,hR0⟩ := Metric.mem_nhds_iff.1
    ((F.erase 0).finite_toSet.isClosed.isOpen_compl.mem_nhds hF0)
  obtain ⟨D,hD⟩ := F.finite_toSet.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let R := max D 0 + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right D 0]
  refine ⟨r,hr,R,hR,?_,?_⟩
  · intro t ht h
    have htF : (t : ℂ) ∈ F.erase 0 := Finset.mem_erase.2 ⟨by exact_mod_cast ht.1.ne',h⟩
    exact hR0 (mem_ball_zero_iff.2 (by simpa [Complex.norm_real,abs_of_pos ht.1] using ht.2)) htF
  · intro t ht h
    have hNorm := mem_closedBall_zero_iff.1 (hD h)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hR.trans_le ht)] at hNorm
    dsimp [R] at ht
    linarith [le_max_left D 0]

/-- A finite actual family of positive lenses admits common physical
ghost values on a single strict further selection. Clean compact tests
only avoid each fixed paid core eventually; intersection with growing
old tails is allowed by the exact paid-core bound. -/
theorem exists_common_native_interior_paid_lens_values
    {ι : Type} [Fintype ι] {origin : ℕ → ℕ} (hOrigin : StrictMono origin)
    (hω : form.IsSymplectic) (D : ContinuationData form)
    {e : R2 × M → W} (he : IsEmbedding e) (heS : ContMDiff IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    {s : ι → R2} (hs : ∀ i, s i ∈ A) {p₀ : M} (hp₀ : p₀ ∈ K)
    {v : ℕ → R2 → M} {V : ℕ → Set R2} (hV : ∀ n, IsOpen (V n))
    (hVA : ∀ n, V n ⊆ A) (hv : ∀ n, ContMDiffOn IR I ∞ (v n) (V n))
    (hvK : ∀ n, MapsTo (v n) (V n) K)
    (hEq : ∀ n z, z ∈ V n → LocalContinuationEquation D (v n) z)
    {c : ι → ℕ → ℂ} {d : ι → ℕ → ℝ} (hd : ∀ i n, 0 < d i n)
    (hc : ∀ i, Tendsto (c i) atTop (𝓝 (Complex.equivRealProdCLM.symm (s i))))
    (hd₀ : ∀ i, Tendsto (d i) atTop (𝓝 0))
    (F : ι → Finset ℂ)
    (hExhaust : ∀ i T, IsCompact T → T ⊆ (↑(F i) : Set ℂ)ᶜ →
      ∀ᶠ n in atTop, MapsTo (L ∘ aff (c i n) (d i n)) T (V n))
    {g : ℕ → ℂ → ℝ} (hg : ∀ n, Integrable (g n)) (hg₀ : ∀ n z, 0 ≤ g n z)
    (hRead : ∀ n z, L z ∈ V n → g n z = localContinuationDensity D (v n) (L z))
    {allowed : ℕ → Set ℂ} {core : ℕ → ℕ → Set ℂ}
    (hPaid : NativeInteriorNeckPaidCoreControl g allowed core)
    (hClean : ∀ i T, IsCompact T → T ⊆ (↑(F i) : Set ℂ)ᶜ →
      (∀ᶠ n in atTop, StripCompactness.affineFootprint (c i n) (d i n) T ⊆ allowed n) ∧
      (∀ m, ∀ᶠ n in atTop, Disjoint (StripCompactness.affineFootprint (c i n) (d i n) T) (core m n))) :
    ∃ (τ : ℕ → ℕ) (q : ι → M), StrictMono τ ∧ StrictMono (origin ∘ τ) ∧
      (∀ i, q i ∈ K) ∧
      ∀ i y, y ∉ F i →
        Tendsto (fun n ↦ v (τ n) (L (aff (c i (τ n)) (d i (τ n)) y))) atTop (𝓝 (q i)) := by
  classical
  let P (i : ι) (ψ : ℕ → ℕ) : Prop := ∃ q ∈ K, ∀ y ∉ F i,
    Tendsto (fun n ↦ v (ψ n) (L (aff (c i (ψ n)) (d i (ψ n)) y))) atTop (𝓝 q)
  have hStep (i : ι) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ P i (ψ ∘ ψ') := by
    obtain ⟨_,_,R,_,_,hXR⟩ := finite_old_lens_clean_positive_real_rays (F i)
    have hVoid (T : Set ℂ) (hT : IsCompact T) (hF : T ⊆ (↑(F i) : Set ℂ)ᶜ) :=
      hPaid.tendsto_test_zero hg₀ (hClean i T hT hF).1 (hClean i T hT hF).2
    obtain ⟨ψ',q,hψ',hq,hvL⟩ :=
      exists_common_native_interior_neck_bypass_value hω D he heS hA hK (hs i) hp₀
        (v := v ∘ ψ) (V := V ∘ ψ) (fun n ↦ hV (ψ n))
        (fun n ↦ hVA (ψ n)) (fun n ↦ hv (ψ n)) (fun n ↦ hvK (ψ n))
        (fun n z hz ↦ hEq (ψ n) z hz)
        (c := c i ∘ ψ) (d := d i ∘ ψ) (fun n ↦ hd i (ψ n))
        ((hc i).comp hψ.tendsto_atTop) ((hd₀ i).comp hψ.tendsto_atTop)
        (F i) (hXR R le_rfl)
        (fun T hT hTF ↦ hψ.tendsto_atTop.eventually (hExhaust i T hT hTF))
        (g := g ∘ ψ) (fun n ↦ hg (ψ n)) (fun n z hz ↦ hRead (ψ n) z hz)
        (fun T hT hTF ↦ (hVoid T hT hTF).comp hψ.tendsto_atTop)
    exact ⟨ψ',hψ',q,hq,fun y hy ↦ hvL y hy⟩
  obtain ⟨τ,hτ,hAll⟩ := simultaneous_strict_refinement (s := (Finset.univ : Finset ι)) (P := P)
    (fun i _ ψ hψ ↦ hStep i ψ hψ) (fun i _ ψ ψ' hψ' h ↦ by
      obtain ⟨q,hq,hV⟩ := h
      exact ⟨q,hq,fun y hy ↦ (hV y hy).comp hψ'.tendsto_atTop⟩)
  choose q hq hVal using fun i ↦ hAll i (Finset.mem_univ i)
  exact ⟨τ,q,hτ,hOrigin.comp hτ,hq,fun i y hy ↦ hVal i y hy⟩

/-- The original real affine rays read the same ghost value on both
sides of its finite occupied lens, without another selection. -/
theorem native_interior_ghost_actual_affine_rays
    {F : Finset ℂ} {q : M} {v : ℕ → R2 → M} {c : ℕ → ℂ} {d : ℕ → ℝ}
    (hVal : ∀ y ∉ F, Tendsto (fun n ↦ v n (L (aff (c n) (d n) y))) atTop (𝓝 q)) :
    ∃ r > 0, ∃ R : ℝ,
      (∀ t ∈ Ioo (0 : ℝ) r, Tendsto (fun n ↦ v n (L (c n + ((d n*t : ℝ) : ℂ)))) atTop (𝓝 q)) ∧
      (∀ t ≥ R, Tendsto (fun n ↦ v n (L (c n + ((d n*t : ℝ) : ℂ)))) atTop (𝓝 q)) := by
  obtain ⟨r,hr,R,_,hSmall,hLarge⟩ := finite_old_lens_clean_positive_real_rays F
  have hRay (t : ℝ) (ht : (t : ℂ) ∉ F) :
      Tendsto (fun n ↦ v n (L (c n+((d n*t : ℝ) : ℂ)))) atTop (𝓝 q) := by
    simpa only [StableExtraction.planeRescale,Complex.real_smul,Complex.ofReal_mul] using hVal (t : ℂ) ht
  exact ⟨r,hr,R,fun t ht ↦ hRay t (hSmall t ht),fun t ht ↦ hRay t (hLarge t ht)⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.finite_old_lens_clean_positive_real_rays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.finite_old_lens_clean_positive_real_rays

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_common_native_interior_paid_lens_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_common_native_interior_paid_lens_values

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_interior_ghost_actual_affine_rays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_interior_ghost_actual_affine_rays
