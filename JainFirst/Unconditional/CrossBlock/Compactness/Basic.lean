module

public import JainFirst.StripBubble2Native
public import JainFirst.Floer.StripLongitudinalShift
public import JainFirst.Native.GluingConstantStrip
public import Mathlib.Geometry.Manifold.WhitneyEmbedding
public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars

/-!
# Basic confinement lemmas for the confined compactness theory

Package P0 of `research/agents/cross_block_bubbles/compactness/PLAN.md`.

* The values of a strip whose compactified map lies in a set `K` lie in `K`, also after a longitudinal shift
  (`Strip.complexMap_mem_of_range_subset`, `Strip.range_longitudinalShift_subset`).
* A locally uniform limit of maps with values in a closed set has values in that set
  (`mem_of_tendstoLocallyUniformlyOn_of_mem`).
* For zero Hamiltonian, finitely many chords give finitely many intersection points
  (`finite_inter_of_finite_chords`), through the constant chords `Native.Gluing.constantChord`.
* The product of the Riemann sphere and a target with a given smooth embedding into a normed space has a smooth
  embedding into a normed space (`exists_onePoint_prod_embedding`): the Whitney embedding of the compact sphere
  times the given embedding. This replaces the Whitney embedding of the compact product `OnePoint ℂ × M` used by
  the compact-target strip fillings.

No compactness of the target is assumed anywhere in this file.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

section Strips

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {x y : HamiltonianChord P L₀ L₁}

/-- Every value of the complex reading of a strip lies in a set containing the range of its compactified map. -/
theorem Strip.complexMap_mem_of_range_subset {u : Strip P x y} {K : Set M}
    (h : range u.map ⊆ K) (z : ℂ) : u.complexMap z ∈ K :=
  h ⟨_, rfl⟩

/-- A longitudinal shift keeps the compactified map in a set containing the original range. -/
theorem Strip.range_longitudinalShift_subset {u : Strip P x y} {K : Set M}
    (h : range u.map ⊆ K) (a : ℝ) : range (u.longitudinalShift a).map ⊆ K := by
  rintro _ ⟨p, rfl⟩
  rw [Strip.longitudinalShift_map, compactStripShift_apply]
  exact h ⟨_, rfl⟩

end Strips

section Limits

variable {M : Type*} [UniformSpace M]

/-- A locally uniform limit of maps with values in a closed set has its values on the domain in that set. -/
theorem mem_of_tendstoLocallyUniformlyOn_of_mem {α : Type*} [TopologicalSpace α] {K : Set M}
    (hK : IsClosed K) {S : Set α} {F : ℕ → α → M} {f : α → M}
    (h : TendstoLocallyUniformlyOn F f atTop S) (hF : ∀ n, ∀ z ∈ S, F n z ∈ K) :
    ∀ z ∈ S, f z ∈ K := fun z hz ↦
  hK.mem_of_tendsto (h.tendsto_at hz) (Eventually.of_forall fun n ↦ hF n z hz)

end Limits

section Chords

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}

/-- For zero Hamiltonian, every intersection point of the two labels is a (constant) chord, so finitely many
chords give finitely many intersection points. -/
theorem finite_inter_of_finite_chords (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (h : Finite (HamiltonianChord P L₀ L₁)) : (L₀ ∩ L₁).Finite := by
  have hinj : Injective (Native.Gluing.constantChord P hH (L₀ := L₀) (L₁ := L₁)) := by
    intro p q hpq
    exact Subtype.ext (congrArg (fun c : HamiltonianChord P L₀ L₁ ↦ c.val chordStart) hpq)
  exact Set.finite_coe_iff.mp (Finite.of_injective _ hinj)

end Chords

section Embedding

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The product of the Riemann sphere with a target that has a smooth embedding `e` into a normed space has a
smooth embedding into a normed space: the Whitney embedding of the compact sphere times `e`. -/
theorem exists_onePoint_prod_embedding {e : M → W} (hemb : IsEmbedding e)
    (he : IsImmersion I 𝓘(ℝ, W) ∞ e) :
    ∃ (n : ℕ) (e' : OnePoint ℂ × M → EuclideanSpace ℝ (Fin n) × W),
      IsEmbedding e' ∧
        IsImmersion (ModelWithCorners.prod 𝓘(ℝ, ℂ) I) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × W) ∞ e' := by
  obtain ⟨n, e₁, he₁, hemb₁, hinj₁⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ)) (M := OnePoint ℂ)
  have hi₁ : IsImmersion 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e₁ :=
    he₁.isImmersion_of_injective_mfderiv (by simp) hinj₁
  refine ⟨n, Prod.map e₁ e, hemb₁.isEmbedding.prodMap hemb, ?_⟩
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hi₁.prodMap he

end Embedding

end JainFirst.Unconditional.CrossBlock.Confined
