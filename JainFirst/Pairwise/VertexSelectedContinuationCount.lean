module

public import JainFirst.Pairwise.VertexContinuationEnergy

/-!
# Continuation counts in increasing longitudinal order

The paper reads a trajectory from its negative end to its positive end.
The fibre from `i` to `j` is therefore the actual native continuation type
with `input = x j` and `output = x i`. The selected chain-map entry uses
only the maximum source columns. Their index-zero fibres are finite by
zero-energy uniqueness. We count these fibres and put zero in the unused
source columns. No count, finiteness,
inverse, or homotopy is required for a minimum source. The one-dimensional
compactification giving the selected chain-map entry remains an explicit
geometric hypothesis.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Manifold LaurentPolynomial

namespace JainFirst.Pairwise

open Floer ReversalCancellation WindingDeformation

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {form : SmoothTwoForm I M} {D₀ : StripData form} {D : ContinuationData form}
  {L₀ L₁ : Set M} {K : Type} [AddCommMonoid K]
  (x : Fin 4 → HamiltonianChord D₀ L₀ L₁)

/-- A paper trajectory from `i` to `j` runs from the negative end `x i`
to the positive end `x j`. The underlying native input/output are swapped. -/
abbrev IncreasingContinuationTrajectory (i j : Fin 4) :=
  NativeContinuationTrajectory (D := D) x j i

omit [T2Space M] in
/-- The paper source is literally the negative compactified end. -/
@[simp] theorem IncreasingContinuationTrajectory.atSource {i j : Fin 4}
    (u : IncreasingContinuationTrajectory (D := D) x i j) (t : ChordInterval) :
    u.map (chordStart, t) = (x i).val t := u.atOutput t

omit [T2Space M] in
/-- The paper target is literally the positive compactified end. -/
@[simp] theorem IncreasingContinuationTrajectory.atTarget {i j : Fin 4}
    (u : IncreasingContinuationTrajectory (D := D) x i j) (t : ChordInterval) :
    u.map (chordFinish, t) = (x j).val t := u.atInput t

/-- Index-zero solutions in increasing longitudinal order. -/
def indexZeroIncreasingContinuation
    (index : ∀ i j, IncreasingContinuationTrajectory (D := D) x i j → ℤ)
    (i j : Fin 4) :=
  {u : IncreasingContinuationTrajectory (D := D) x i j // index i j u = 0}

/-- Selected increasing-order fibres are finite by the native zero-energy
uniqueness theorem, applied with the endpoint indices explicitly reversed. -/
theorem indexZeroIncreasingContinuation_finite
    (index : ∀ i j, IncreasingContinuationTrajectory (D := D) x i j → ℤ)
    (i j : Fin 4)
    (henergy : ∀ u : IncreasingContinuationTrajectory (D := D) x i j,
      index i j u = 0 → u.energy ≤ 0) :
    Finite (indexZeroIncreasingContinuation x index i j) :=
  indexZeroContinuation_finite x (fun a b u ↦ index b a u) j i henergy

variable (index : ∀ i j, IncreasingContinuationTrajectory (D := D) x i j → ℤ)
  (weight : ∀ {i j}, IncreasingContinuationTrajectory (D := D) x i j → K)
  (henergy : ∀ i, i = 0 ∨ i = 2 → ∀ j (u : IncreasingContinuationTrajectory (D := D) x i j),
    index i j u = 0 → u.energy ≤ 0)

/-- Count only index-zero continuation solutions leaving a maximum.
Finiteness is derived from the native zero-energy theorem. Unused columns
are assigned zero and are not asserted to be full continuation counts. -/
def increasingMaximumContinuationCount : Matrix (Fin 4) (Fin 4) K := fun j i ↦
  if hi : i = 0 ∨ i = 2 then
    let : Finite (indexZeroIncreasingContinuation x index i j) :=
      indexZeroIncreasingContinuation_finite x index i j (henergy i hi j)
    let : Fintype (indexZeroIncreasingContinuation x index i j) := Fintype.ofFinite _
    ∑ u : indexZeroIncreasingContinuation x index i j, weight u.val
  else 0

/-- The two selected columns are stationary unit columns; no global finite
continuation matrix is assumed. -/
theorem increasingMaximumContinuationCount_column [One K]
    (hH : ∀ z p, D.hamiltonian (z, p) = D₀.hamiltonian (z.2, p))
    (hx : Injective x) (i : Fin 4) (hi : i = 0 ∨ i = 2)
    (hindex : index i i (stationaryContinuationStrip D₀ D hH (x i)) = 0)
    (hweight : weight (stationaryContinuationStrip D₀ D hH (x i)) = 1) :
    ∀ j, increasingMaximumContinuationCount x index weight henergy j i =
      if j = i then 1 else 0 := by
  intro j
  let : Finite (indexZeroIncreasingContinuation x index i j) :=
    indexZeroIncreasingContinuation_finite x index i j (henergy i hi j)
  let : Fintype (indexZeroIncreasingContinuation x index i j) := Fintype.ofFinite _
  simp only [increasingMaximumContinuationCount, dite_eq_left hi]
  by_cases hji : j = i
  · subst j
    let u₀ : indexZeroIncreasingContinuation x index i i :=
      ⟨stationaryContinuationStrip D₀ D hH (x i), hindex⟩
    have huniq : ∀ u : indexZeroIncreasingContinuation x index i i, u = u₀ := by
      intro u
      apply Subtype.ext
      exact stationaryContinuationStrip_unique D₀ D hH (x i) u.val
        (le_antisymm (henergy i hi i u.val u.property) u.val.energy_nonneg)
    let : Unique (indexZeroIncreasingContinuation x index i i) := ⟨⟨u₀⟩, huniq⟩
    simp only [Fintype.sum_unique, ↓reduceIte]
    exact (congrArg (fun u : indexZeroIncreasingContinuation x index i i ↦ weight u.val)
      (huniq default)).trans hweight
  · have : IsEmpty (indexZeroIncreasingContinuation x index i j) := ⟨fun u ↦ by
      have he : u.val.energy = 0 :=
        le_antisymm (henergy i hi j u.val u.property) u.val.energy_nonneg
      have hend := u.val.input_eq_output_of_energy_eq_zero he
      exact hji (hx (Subtype.ext hend))⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, hji, ↓reduceIte]

omit [T2Space M] in
/-- The affine area-index calculation gives the required nonpositive energy
for each selected native fibre, with no parity or finiteness premise. -/
theorem maximumIncreasingContinuation_nonpositive_of_affineEnergy {δ : ℝ} (hδ : δ < Real.pi)
    (hE : ∀ i, i = 0 ∨ i = 2 → ∀ j (u : IncreasingContinuationTrajectory (D := D) x i j),
      u.energy = vertexAffineEnergy δ (index i j u) i j) :
    ∀ i, i = 0 ∨ i = 2 → ∀ j (u : IncreasingContinuationTrajectory (D := D) x i j),
      index i j u = 0 → u.energy ≤ 0 := by
  intro i hi j u hu
  rw [hE i hi j u, hu, vertexAffineEnergy_zero]
  exact vertexContinuationEnergy_maximum_nonpos hδ i j hi

end JainFirst.Pairwise

namespace JainFirst.Pairwise.VertexStrips

open Floer ReversalCancellation WindingDeformation

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {form : SmoothTwoForm I M} {D₀ : StripData form} {D : ContinuationData form}
  {L₀ L₁ : Set M} {K : Type} [Field K] [CharP K 2] {f : Fin 3 → Kˣ}
  (S : VertexStrips f)

/-- Vertex cancellation using only the two actual maximum continuation
fibres and the selected chain-map entry. The affine energy-index attachment,
stationary index/weight normalizations and selected compactification identity
are retained as explicit geometric inputs. -/
theorem count_zero_of_increasingMaximumContinuation
    (x : Fin 4 → HamiltonianChord D₀ L₀ L₁)
    (index : ∀ i j, IncreasingContinuationTrajectory (D := D) x i j → ℤ)
    (weight : ∀ {i j}, IncreasingContinuationTrajectory (D := D) x i j → K)
    (henergy : ∀ i, i = 0 ∨ i = 2 → ∀ j (u : IncreasingContinuationTrajectory (D := D) x i j),
      index i j u = 0 → u.energy ≤ 0)
    (hH : ∀ z p, D.hamiltonian (z, p) = D₀.hamiltonian (z.2, p))
    (hx : Injective x)
    (hindex : ∀ i, i = 0 ∨ i = 2 →
      index i i (stationaryContinuationStrip D₀ D hH (x i)) = 0)
    (hweight : ∀ i, i = 0 ∨ i = 2 →
      weight (stationaryContinuationStrip D₀ D hH (x i)) = 1)
    (n : ∀ {i j}, S.Strip i j → ℤ)
    (hn : ∀ {i j} (u : S.Strip i j), S.mark u = decide ((n u : ZMod 2) = 1))
    (W : K[T;T⁻¹]) (hW : firstJet W = 0)
    (ePos eNeg s₁ s₂ s₃ s₄ : K)
    (hshape : S.count = differential ePos eNeg s₁ s₂ s₃ s₄)
    (hcurve : S.windingMatrix n * S.windingMatrix n = Matrix.scalar (Fin 4) W)
    (Dρ : Matrix (Fin 4) (Fin 4) K) (g : Fin 4 → Kˣ)
    (hentry : (S.count * increasingMaximumContinuationCount x index weight henergy) 2 0 =
      (increasingMaximumContinuationCount x index weight henergy * Dρ) 2 0)
    (hG : Dρ * Matrix.diagonal (fun i ↦ (g i : K)) =
      Matrix.diagonal (fun i ↦ (g i : K)) * reversal S.count)
    (hmarkedPos : S.odd 1 0 ≠ 0) (hmarkedNeg : S.odd 3 2 ≠ 0) :
    S.count = 0 := by
  have hPos := increasingMaximumContinuationCount_column x index weight henergy hH hx 0
    (Or.inl rfl) (hindex 0 (Or.inl rfl)) (hweight 0 (Or.inl rfl))
  have hNeg := increasingMaximumContinuationCount_column x index weight henergy hH hx 2
    (Or.inr rfl) (hindex 2 (Or.inr rfl)) (hweight 2 (Or.inr rfl))
  exact S.count_zero_of_winding_curvature_and_selectedContinuation n hn W hW
    ePos eNeg s₁ s₂ s₃ s₄ hshape hcurve Dρ
    (increasingMaximumContinuationCount x index weight henergy) g hPos hNeg hentry hG
    hmarkedPos hmarkedNeg

/-- The integrated criterion with the paper's affine energy formula in its
literal negative-end-to-positive-end order. The underlying native trajectory
has input `x j` and output `x i`; no sign or end-order convention is deferred. -/
theorem count_zero_of_increasingMaximumContinuation_of_affineEnergy
    (x : Fin 4 → HamiltonianChord D₀ L₀ L₁)
    (index : ∀ i j, IncreasingContinuationTrajectory (D := D) x i j → ℤ)
    (weight : ∀ {i j}, IncreasingContinuationTrajectory (D := D) x i j → K)
    {δ : ℝ} (hδ : δ < Real.pi)
    (henergy : ∀ i, i = 0 ∨ i = 2 → ∀ j (u : IncreasingContinuationTrajectory (D := D) x i j),
      u.energy = vertexAffineEnergy δ (index i j u) i j)
    (hH : ∀ z p, D.hamiltonian (z, p) = D₀.hamiltonian (z.2, p))
    (hx : Injective x)
    (hindex : ∀ i, i = 0 ∨ i = 2 →
      index i i (stationaryContinuationStrip D₀ D hH (x i)) = 0)
    (hweight : ∀ i, i = 0 ∨ i = 2 →
      weight (stationaryContinuationStrip D₀ D hH (x i)) = 1)
    (n : ∀ {i j}, S.Strip i j → ℤ)
    (hn : ∀ {i j} (u : S.Strip i j), S.mark u = decide ((n u : ZMod 2) = 1))
    (W : K[T;T⁻¹]) (hW : firstJet W = 0)
    (ePos eNeg s₁ s₂ s₃ s₄ : K)
    (hshape : S.count = differential ePos eNeg s₁ s₂ s₃ s₄)
    (hcurve : S.windingMatrix n * S.windingMatrix n = Matrix.scalar (Fin 4) W)
    (Dρ : Matrix (Fin 4) (Fin 4) K) (g : Fin 4 → Kˣ)
    (hentry :
      let C := increasingMaximumContinuationCount x index weight
        (maximumIncreasingContinuation_nonpositive_of_affineEnergy x index hδ henergy)
      (S.count * C) 2 0 = (C * Dρ) 2 0)
    (hG : Dρ * Matrix.diagonal (fun i ↦ (g i : K)) =
      Matrix.diagonal (fun i ↦ (g i : K)) * reversal S.count)
    (hmarkedPos : S.odd 1 0 ≠ 0) (hmarkedNeg : S.odd 3 2 ≠ 0) :
    S.count = 0 :=
  S.count_zero_of_increasingMaximumContinuation x index weight
    (maximumIncreasingContinuation_nonpositive_of_affineEnergy x index hδ henergy)
    hH hx hindex hweight n hn W hW ePos eNeg s₁ s₂ s₃ s₄ hshape hcurve Dρ g
    hentry hG hmarkedPos hmarkedNeg

end JainFirst.Pairwise.VertexStrips
