module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonZero
public import JainFirst.Unconditional.ContinuationBubbles.FiniteRadialBandsOrdered
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling

/-! Actual ordered radial width mark readout on one original selection.
Every interior ghost mark has both literal physical affine ray samples.
No empty-gap comparison or global residual claim is made here. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15500000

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

/-- Convert a zero clean compact rescaled mass into zero mass over its
literal original affine footprint. The actual Jacobian is retained. -/
theorem native_interior_lens_zero_mass_original_footprint
    {c : ℕ → ℂ} {d : ℕ → ℝ} {g : ℕ → ℂ → ℝ} {T : Set ℂ}
    (hT : IsCompact T) (hd : ∀ n, d n ≠ 0)
    (hMass : Tendsto (fun n ↦ ∫ z in T, (d n)^2*g n (aff (c n) (d n) z)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z in StripCompactness.affineFootprint (c n) (d n) T,g n z) atTop (𝓝 0) := by
  refine hMass.congr fun n ↦ ?_
  exact (StripCompactness.integral_affineFootprint hT.measurableSet (c n) (hd n) (g n)).symm

/-- The finite radial representatives can be replaced by literally
chosen physical end/lens widths in the same comparable classes. Strict
radial order is unchanged, so the edge hypotheses still apply to those
literal replacement widths, not just the arbitrary representatives. -/
theorem native_fin_radial_order_of_actual_comparable_widths
    {J : Type*} {m : ℕ} (e : Fin (m+1) → J)
    {r : J → ℕ → ℝ} {w : Fin (m+1) → ℕ → ℝ}
    (hr : ∀ i, ∀ᶠ n in atTop, r (e i) n ≠ 0)
    (hw : ∀ i, ∀ᶠ n in atTop, w i n ≠ 0)
    (hOrder : ∀ i j, i < j → RadialBelow (r (e i)) (r (e j)))
    (hWidths : ∀ i, RadialComparable (w i) (r (e i))) :
    ∀ i j, i < j → RadialBelow (w i) (w j) := by
  intro i j hij
  exact radialBelow_comparable_trans (hr j) (hw j)
    (radialComparable_below_trans (hr i) (hr j) (hWidths i) (hOrder i j hij))
    (radialComparable_symm (hWidths j))

/-- The strict middle indices are the occupied ghost lenses; the two
ends are the original child and parent samples. No new chart is
inserted by forming this finite mark chain. -/
def InteriorNeckMiddleIndex (m : ℕ) := {i : Fin (m+1) // i ≠ 0 ∧ i ≠ Fin.last m}

instance (m : ℕ) : Finite (InteriorNeckMiddleIndex m) :=
  inferInstanceAs (Finite {i : Fin (m+1) // i ≠ 0 ∧ i ≠ Fin.last m})

/-- Literal submitted samplings for an ordered radial chain. Gap
comparison may use these marks without reindexing the native family. -/
structure NativeInteriorOrderedMarkReadout {m : ℕ}
    (v : ℕ → R2 → M) (c : ℕ → ℂ) (w : Fin (m+1) → ℕ → ℝ) (K : Set M)
    (p q : M) (F : InteriorNeckMiddleIndex m → Finset ℂ) where
  mark : Fin (m+1) → M
  first : mark 0 = q
  last : mark (Fin.last m) = p
  confined : ∀ i, mark i ∈ K
  ghost : ∀ (i : InteriorNeckMiddleIndex m) z, z ∉ F i →
    Tendsto (fun n ↦ v n (L (aff (c n) (w i.1 n) z))) atTop (𝓝 (mark i.1))
  outer : ∀ j : Fin (m+1), j ≠ 0 →
    ∃ f : ℝ → M, (∀ t, f t ∈ K) ∧ Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (mark j)) ∧
      ∃ b > 0, ∀ t ∈ Ioo 0 b,
        Tendsto (fun n ↦ v n (L (c n + (w j n*t : ℝ)))) atTop (𝓝 (f t))
  inner : ∀ j : Fin (m+1), j ≠ Fin.last m →
    ∃ f : ℝ → M, (∀ t, f t ∈ K) ∧ Tendsto f atTop (𝓝 (mark j)) ∧
      ∃ a : ℝ, ∀ t ≥ a,
        Tendsto (fun n ↦ v n (L (c n + (w j n*t : ℝ)))) atTop (𝓝 (f t))

/-- From actual zero mass of each clean fixed ghost test, extract
all ghost/native endpoint samples on the same original selection.
Each original consecutive band has its own true outer source ball
on that selection. This is the genuine input to an empty-gap
comparison and makes no paid or total-residual premise. -/
theorem exists_native_interior_ordered_mark_readout
    {m : ℕ} (hm : 0 < m) {origin : ℕ → ℕ} (hOrigin : StrictMono origin)
    (hω : form.IsSymplectic) (D : ContinuationData form)
    {e : R2 × M → W} (he : IsEmbedding e) (heS : ContMDiff IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    {s : R2} (hs : s ∈ A) {p q : M} (hp : p ∈ K) (hq : q ∈ K)
    {v : ℕ → R2 → M} {V : ℕ → Set R2} (hV : ∀ n, IsOpen (V n))
    (hVA : ∀ n, V n ⊆ A) (hv : ∀ n, ContMDiffOn IR I ∞ (v n) (V n))
    (hvK : ∀ n, MapsTo (v n) (V n) K)
    (hEq : ∀ n z, z ∈ V n → LocalContinuationEquation D (v n) z)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 (Complex.equivRealProdCLM.symm s)))
    (w : Fin (m+1) → ℕ → ℝ) (hw : ∀ i n, 0 < w i n)
    (hw₀ : ∀ i, Tendsto (w i) atTop (𝓝 0))
    (hRadial : ∀ i j, i < j → RadialBelow (w i) (w j))
    {μ : ℝ} (hμ : 0 < μ)
    (hPhysical : ∀ᶠ n in atTop, MapsTo L (ball (c n) (μ*w (Fin.last m) n)) (V n))
    {g : ℕ → ℂ → ℝ} (hg : ∀ n, Integrable (g n))
    (hRead : ∀ n z, L z ∈ V n → g n z = localContinuationDensity D (v n) (L z))
    (F : InteriorNeckMiddleIndex m → Finset ℂ)
    (hVoid : ∀ i T, IsCompact T → T ⊆ (↑(F i) : Set ℂ)ᶜ →
      Tendsto (fun n ↦ ∫ z in StripCompactness.affineFootprint (c n) (w i.1 n) T, g n z) atTop (𝓝 0))
    {parent child : ℝ → M} (hPK : ∀ t, parent t ∈ K) (hCK : ∀ R, child R ∈ K)
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 p))
    (hChild : Tendsto child atTop (𝓝 q))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo 0 rParent,
      Tendsto (fun n ↦ v n (L (c n + (w (Fin.last m) n*t : ℝ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ R ≥ rChild, Tendsto (fun n ↦ v n (L (c n + (w 0 n*R : ℝ)))) atTop (𝓝 (child R))) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (origin ∘ τ) ∧
      (∀ i, ∀ᶠ n in atTop, MapsTo L (ball (c (τ n)) (μ*w i (τ n))) (V (τ n))) ∧
      Nonempty (NativeInteriorOrderedMarkReadout (v ∘ τ) (c ∘ τ) (fun i ↦ w i ∘ τ) K p q F) := by
  classical
  let _ : Fintype (InteriorNeckMiddleIndex m) := Fintype.ofFinite _
  have hEndNe : (0 : Fin (m+1)) ≠ Fin.last m := by
    intro heq
    have hz : 0 = m := congrArg Fin.val heq
    omega
  have hSlope (i : InteriorNeckMiddleIndex m) :
      RadialBelow (w i.1) (w (Fin.last m)) :=
    hRadial _ _ (lt_of_le_of_ne (Fin.le_last _) i.2.2)
  obtain ⟨τ,Q,hτ,hOriginτ,hQ,hLens⟩ :=
    exists_common_native_interior_lens_values_of_outer_ball_and_zero_clean_mass hOrigin
      hω D he heS hA hK (fun _ : InteriorNeckMiddleIndex m ↦ hs) hp
      hV hVA hv hvK hEq (fun i n ↦ hw i.1 n) (fun _ ↦ hc) (fun i ↦ hw₀ i.1) F
      (hw (Fin.last m)) hSlope hμ (fun _ ↦ hPhysical) hg hRead hVoid
  let mark (j : Fin (m+1)) : M :=
    if h0 : j = 0 then q else if hL : j = Fin.last m then p else Q ⟨j,h0,hL⟩
  have hMark0 : mark 0 = q := by simp [mark]
  have hMarkLast : mark (Fin.last m) = p := by simp [mark,hEndNe.symm]
  have hMarkMid (i : InteriorNeckMiddleIndex m) : mark i.1 = Q i := by
    simp [mark,i.2.1,i.2.2]
  have hMarkK (j : Fin (m+1)) : mark j ∈ K := by
    by_cases h0 : j = 0
    · simpa only [h0,hMark0] using hq
    by_cases hLast : j = Fin.last m
    · simpa only [hLast,hMarkLast] using hp
    exact (hMarkMid ⟨j,h0,hLast⟩).symm ▸ hQ ⟨j,h0,hLast⟩
  have hNativeGhost (i : InteriorNeckMiddleIndex m) :=
    native_interior_ghost_actual_affine_rays (v := v ∘ τ) (c := c ∘ τ) (d := w i.1 ∘ τ)
      (fun z hz ↦ hLens i z hz)
  have hOuter (j : Fin (m+1)) (hj : j ≠ 0) :
      ∃ f : ℝ → M, (∀ t, f t ∈ K) ∧ Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (mark j)) ∧
        ∃ b > 0, ∀ t ∈ Ioo 0 b,
          Tendsto (fun n ↦ v (τ n) (L (c (τ n) + (w j (τ n)*t : ℝ)))) atTop (𝓝 (f t)) := by
    by_cases hL : j = Fin.last m
    · subst j
      exact ⟨parent,hPK,hMarkLast.symm ▸ hParent,rParent,hrParent,
        fun t ht ↦ (hOut t ht).comp hτ.tendsto_atTop⟩
    · let i : InteriorNeckMiddleIndex m := ⟨j,hj,hL⟩
      obtain ⟨b,hb,_,hSmall,_⟩ := hNativeGhost i
      exact ⟨fun _ ↦ Q i,fun _ ↦ hQ i,(hMarkMid i).symm ▸ tendsto_const_nhds,b,hb,hSmall⟩
  have hInner (j : Fin (m+1)) (hj : j ≠ Fin.last m) :
      ∃ f : ℝ → M, (∀ t, f t ∈ K) ∧ Tendsto f atTop (𝓝 (mark j)) ∧
        ∃ a : ℝ, ∀ t ≥ a,
          Tendsto (fun n ↦ v (τ n) (L (c (τ n) + (w j (τ n)*t : ℝ)))) atTop (𝓝 (f t)) := by
    by_cases h0 : j = 0
    · subst j
      exact ⟨child,hCK,hMark0.symm ▸ hChild,rChild,
        fun t ht ↦ (hIn t ht).comp hτ.tendsto_atTop⟩
    · let i : InteriorNeckMiddleIndex m := ⟨j,h0,hj⟩
      obtain ⟨_,_,a,_,hLarge⟩ := hNativeGhost i
      exact ⟨fun _ ↦ Q i,fun _ ↦ hQ i,(hMarkMid i).symm ▸ tendsto_const_nhds,a,hLarge⟩
  have hBall (j : Fin (m+1)) :
      ∀ᶠ n in atTop, MapsTo L (ball (c (τ n)) (μ*w j (τ n))) (V (τ n)) := by
    by_cases hj : j = Fin.last m
    · subst j
      exact hτ.tendsto_atTop.eventually hPhysical
    · have hRatio := hRadial j (Fin.last m) (lt_of_le_of_ne (Fin.le_last _) hj)
      have hLt : ∀ᶠ n in atTop, w j n < w (Fin.last m) n := by
        filter_upwards [hRatio.eventually (Iio_mem_nhds one_pos)] with n hn
        change w j n/w (Fin.last m) n < 1 at hn
        simpa only [one_mul] using (div_lt_iff₀ (hw _ n)).1 hn
      filter_upwards [hτ.tendsto_atTop.eventually hPhysical,hτ.tendsto_atTop.eventually hLt] with n hN hL
      exact hN.mono_left (ball_subset_ball (mul_le_mul_of_nonneg_left hL.le hμ.le))
  refine ⟨τ,hτ,hOriginτ,hBall,⟨?_⟩⟩
  exact
    { mark := mark
      first := hMark0
      last := hMarkLast
      confined := hMarkK
      ghost := fun i z hz ↦ (hMarkMid i).symm ▸ hLens i z hz
      outer := hOuter
      inner := hInner }

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_fin_radial_order_of_actual_comparable_widths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_fin_radial_order_of_actual_comparable_widths

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_interior_ordered_mark_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_interior_ordered_mark_readout

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_interior_lens_zero_mass_original_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_interior_lens_zero_mass_original_footprint
