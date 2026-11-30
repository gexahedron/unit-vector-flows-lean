module

public import JainFirst.GraphNativeStripLevelNecks
public import JainFirst.NativeStripExteriorCuts
import all JainFirst.GraphNativeStripLevelNecks

/-! # The extreme extracted graph levels retain the original external chords -/

public noncomputable section

open Filter Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "modelS" => sphereProductModel (Dart E)
local notation "formS" => sphereProductForm (Dart E)
local notation "hω" => sphereProductForm_isSymplectic (Dart E)
local notation "Label" => Option V2.Label
local notation "L" X => V2.decoratedLabels G X
local notation "T" => Icc (0 : ℝ) 1

/-- A nonempty selected list has the original true output and input chords.
The two finite exterior gap energies and the area of the two discarded
outer tails tend to zero in the original physical measure. -/
theorem graphNativeStrip_exterior_necks_match
    (pair : Label → Label → StripData (I := modelS) formS)
    (hH : ∀ X Y, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (X Y : Label) {input output : HamiltonianChord (I := modelS) (pair X Y) (L X) (L Y)}
    (u : ℕ → Strip (I := modelS) (pair X Y) input output)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    {N : ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, GraphNativeStripProfile (G := G) (X := X) (Y := Y) u (c i) χ)
    (σ : ℕ → ℕ) (R : ℕ → ℝ)
    (hR : ∀ n, 0 < R n)
    (hOrder : ∀ i j, i < j → ∀ n, c i (σ n) + R n < c j (σ n) - R n)
    (hSmall : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ k, R n ≤ |s - c k (σ n)|) → (u (σ n)).longitudinalWindowMass s 2 < ε)
    (hLeft : Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (u (σ n))).slice (c 0 (σ n) - R n))
      atTop (𝓝 (ContinuousMap.const ChordInterval ((p 0).output.val chordStart))))
    (hRight : Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (u (σ n))).slice (c (Fin.last N) (σ n) + R n))
      atTop (𝓝 (ContinuousMap.const ChordInterval ((p (Fin.last N)).input.val chordStart)))) :
    let a := fun n ↦ c 0 (σ n) - R n
    let b := fun n ↦ c (Fin.last N) (σ n) + R n
    output = (p 0).output ∧ (p (Fin.last N)).input = input ∧
      ∃ l r : ℕ → ℝ, (∀ n, l n < a n ∧ b n < r n) ∧
        Tendsto (fun n ↦ ∫ z in Icc (l n) (a n) ×ˢ T, stripDensity (pair X Y) (u (σ n)).map z)
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫ z in Icc (b n) (r n) ×ˢ T, stripDensity (pair X Y) (u (σ n)).map z)
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫ z in Iic (l n) ×ˢ T, stripDensity (pair X Y) (u (σ n)).map z)
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫ z in Ici (r n) ×ˢ T, stripDensity (pair X Y) (u (σ n)).map z)
          atTop (𝓝 0) := by
  let a (n : ℕ) := c 0 (σ n) - R n
  let b (n : ℕ) := c (Fin.last N) (σ n) + R n
  obtain ⟨l, r, hlr, hOut, hIn, hEl, hEr⟩ := exists_hamiltonianStrip_exterior_cuts hω (u ∘ σ) a b
  have hMono (n : ℕ) : Monotone (fun k : Fin (N + 1) ↦ c k (σ n)) := by
    intro k j hkj
    rcases hkj.lt_or_eq with hk | rfl
    · have hh := hOrder k j hk n
      exact le_of_lt (by linarith only [hh, hR n])
    exact le_rfl
  have hMl (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ s ∈ Icc (l n) (a n), (u (σ n)).longitudinalWindowMass s 2 < ε := by
    filter_upwards [hSmall ε hε] with n hn s hs
    refine hn s fun k ↦ ?_
    have hk := hMono n (Fin.zero_le k)
    have ha : s ≤ c 0 (σ n) - R n := hs.2
    exact (by linarith only [hk, ha] : R n ≤ -(s - c k (σ n))).trans (neg_le_abs _)
  have hMr (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ s ∈ Icc (b n) (r n), (u (σ n)).longitudinalWindowMass s 2 < ε := by
    filter_upwards [hSmall ε hε] with n hn s hs
    refine hn s fun k ↦ ?_
    have hk := hMono n (Fin.le_last k)
    have hb : c (Fin.last N) (σ n) + R n ≤ s := hs.1
    exact (by linarith only [hk, hb] : R n ≤ s - c k (σ n)).trans (le_abs_self _)
  have hM₀ := graphNativeStrip_neck_at_chord G φ pair hH X Y output (p 0).output (u ∘ σ)
    (fun n ↦ hA (σ n)) l a (Eventually.of_forall fun n ↦ (hlr n).1) hMl hOut hLeft
  have hM₁ := graphNativeStrip_neck_at_chord G φ pair hH X Y (p (Fin.last N)).input input (u ∘ σ)
    (fun n ↦ hA (σ n)) b r (Eventually.of_forall fun n ↦ (hlr n).2) hMr hRight hIn
  exact ⟨hM₀.1, hM₁.1, l, r, hlr, hM₀.2, hM₁.2, hEl, hEr⟩

end JainFirst.Floer.V4
