module

public import JainFirst.Unconditional.ProductModel.PiMorse
public import JainFirst.PaperFaithful.Pearl2.TrineMorse
public import JainFirst.Floer.V4.Cards.Generators2Branes
public import TauCeti.Geometry.Manifold.Morse.Sphere.Basic

/-!
# The separated Morse functions of the local product models

Manuscript (`paper/v2_simplified_main/torus_generation_route.tex`, revision 6):

* §4.2, Lemma "Products of weighted trines" (`lem:vertex-product-hf`): *Use the separated sum of
  the ordinary projective quadratic Morse functions, each with eigenvalues `0, 1, 2, 3`.* With
  Lemma 4.3 (`lem:product-raising`) this is the perfect Morse function with generators `x_a`,
  `a ∈ {0, …, 3}^Λ`, of Morse index `|a| = ∑ v, a v`.
* §4.3, Lemma `lem:edge`: *Choose a height function on `A ≅ S²`*; on the edge product this is the
  separated sum of height functions, with generators `E → Fin 2` and even indices.

This file fixes these functions on the literal parameter manifolds of the graph branes
(`Floer.V4.vertexBraneParam : (V → TrineLevel) → Dart E → UnitSphere` and
`Floer.V4.edgeBraneParam : (E → UnitSphere) → Dart E → UnitSphere`), in their product atlases
(`ModelWithCorners.pi`), and proves that they are Morse, that their critical points are
exactly the tuples `V → Fin 4`, respectively `E → Fin 2`, and computes the Morse indices.
This is the Morse-function part of clause (a) of the node `local-product-data`
(`research/agents/local_product/STATE.md`); the Weinstein neighbourhood, the Hamiltonian, its
chords, the reference caps and the regular strip data are separate statements.

The trine factor is `PaperFaithful.Pearl2.trineProjectiveMorseFunction`, the projective moment
function `[x] ↦ (∑ k, k x_k²) / ∑ k, x_k²` on `ℝℙ³` (`Floer.V5.Morse3.rp3Function`, weights
`0, 1, 2, 3`) transported to the actual regular-level trine by the constructed diffeomorphism
`PaperFaithful.Pearl2.projectiveTrineDiffeomorph`. The sphere factor is Tau Ceti's height
function `TauCeti.sphereHeight` with the fixed axis `edgeHeightAxis`.
-/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff Manifold BigOperators

namespace JainFirst.Unconditional.ProductModel

open TauCeti JainFirst.PaperFaithful.Pearl2

set_option autoImplicit false

/-! ### The vertex product -/

section Vertex

variable (V : Type) [Fintype V]

/-- The atlas of the vertex brane parameter manifold `V → TrineLevel`; it is the model of
`Floer.V4.contMDiff_vertexBraneParam`. -/
abbrev vertexModel := piModel (Fin 3 → ℝ) V

/-- **The separated projective quadratic Morse function on the full vertex product**: the sum
over the vertices of the trine Morse function with eigenvalues `0, 1, 2, 3`. -/
def vertexProductMorse : (V → TrineLevel) → ℝ :=
  piSum fun _ : V ↦ trineProjectiveMorseFunction

variable {V}

/-- The critical tuple with label `a v ∈ {0, 1, 2, 3}` at the vertex `v`. -/
def vertexMorseCritical (a : V → Fin 4) : V → TrineLevel :=
  fun v ↦ trineMorseCriticalPoint (a v)

/-- The four trine critical points are distinct: their Morse indices are `0, 1, 2, 3`. -/
theorem trineMorseCriticalPoint_injective : Injective trineMorseCriticalPoint := by
  intro k l h
  have hk := trineMorseCriticalPoint_index k
  rw [h, trineMorseCriticalPoint_index l] at hk
  exact Fin.ext hk.symm

omit [Fintype V] in
theorem vertexMorseCritical_injective : Injective (vertexMorseCritical (V := V)) :=
  fun _ _ h ↦ funext fun v ↦ trineMorseCriticalPoint_injective (congrFun h v)

private theorem trine_contMDiff : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) 2 trineProjectiveMorseFunction :=
  trineProjectiveMorseFunction_isMorse.contMDiff.of_le (by simp)

/-- The vertex product function is Morse in the product atlas of the vertex brane. -/
theorem isMorse_vertexProductMorse : IsMorse (vertexModel V) (vertexProductMorse V) :=
  isMorse_piSum fun _ ↦ trineProjectiveMorseFunction_isMorse

/-- **The critical points of the vertex product function are exactly the tuples
`V → Fin 4`.** -/
theorem criticalPoints_vertexProductMorse :
    criticalPoints (vertexModel V) (vertexProductMorse V) = range (vertexMorseCritical (V := V)) := by
  ext p
  rw [vertexProductMorse, mem_criticalPoints_piSum_iff fun _ ↦ trine_contMDiff]
  simp only [trineProjectiveMorseFunction_criticalPoints, mem_range]
  constructor
  · intro h
    choose a ha using h
    exact ⟨a, funext ha⟩
  · rintro ⟨a, rfl⟩ v
    exact ⟨a v, rfl⟩

/-- The generators of the vertex product Morse complex: `V → Fin 4`. -/
def vertexCriticalEquiv :
    (V → Fin 4) ≃ criticalPoints (vertexModel V) (vertexProductMorse V) :=
  Equiv.ofBijective
    (fun a ↦ ⟨vertexMorseCritical a, criticalPoints_vertexProductMorse (V := V) ▸ mem_range_self a⟩)
    ⟨fun a b h ↦ vertexMorseCritical_injective (congrArg Subtype.val h), fun p ↦ by
      have hp : (p : V → TrineLevel) ∈ range (vertexMorseCritical (V := V)) := by
        rw [← criticalPoints_vertexProductMorse]
        exact p.2
      obtain ⟨a, ha⟩ := hp
      exact ⟨a, Subtype.ext ha⟩⟩

@[simp]
theorem vertexCriticalEquiv_apply (a : V → Fin 4) :
    (vertexCriticalEquiv a : V → TrineLevel) = vertexMorseCritical a :=
  rfl

/-- **The Morse index of the generator `a` is `|a| = ∑ v, a v`.** -/
theorem manifoldMorseIndex_vertexMorseCritical (a : V → Fin 4) :
    manifoldMorseIndex (vertexModel V) (vertexProductMorse V) (vertexMorseCritical a) =
      ∑ v, (a v : ℕ) := by
  rw [vertexProductMorse, manifoldMorseIndex_piSum (fun _ ↦ trine_contMDiff)]
  exact Finset.sum_congr rfl fun v _ ↦ trineMorseCriticalPoint_index (a v)

/-- The unique generator of index zero is the all-minimum tuple. -/
theorem manifoldMorseIndex_vertexMorseCritical_eq_zero_iff (a : V → Fin 4) :
    manifoldMorseIndex (vertexModel V) (vertexProductMorse V) (vertexMorseCritical a) = 0 ↔
      a = fun _ ↦ 0 := by
  rw [manifoldMorseIndex_vertexMorseCritical, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext v
    exact Fin.ext (h v (Finset.mem_univ v))
  · rintro rfl v _
    rfl

end Vertex

/-! ### The edge product -/

section Edge

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩

variable (E : Type) [Fintype E]

/-- The atlas of the edge brane parameter manifold `E → UnitSphere`
(`Floer.sphereProductModel E`). -/
abbrev edgeModel := piModel (EuclideanSpace ℝ (Fin 2)) E

/-- The fixed height axis of every antidiagonal factor. -/
def edgeHeightAxis : UnitSphere :=
  ⟨EuclideanSpace.single 2 1, by simp⟩

/-- **The separated height function on the full edge product.** -/
def edgeProductMorse : (E → UnitSphere) → ℝ :=
  piSum fun _ : E ↦ sphereHeight edgeHeightAxis

variable {E}

/-- The two critical points of one height function: `0 ↦` the minimum `-axis`, `1 ↦` the
maximum `axis`. -/
def sphereHeightCritical (k : Fin 2) : UnitSphere :=
  if k = 0 then -edgeHeightAxis else edgeHeightAxis

/-- The critical tuple with label `b e ∈ {0, 1}` at the edge `e`. -/
def edgeMorseCritical (b : E → Fin 2) : E → UnitSphere :=
  fun e ↦ sphereHeightCritical (b e)

theorem edgeHeightAxis_ne_neg : edgeHeightAxis ≠ -edgeHeightAxis := by
  intro h
  have h1 := congrArg (fun x : UnitSphere ↦ (x : Vec3) 2) h
  simp [edgeHeightAxis] at h1
  norm_num at h1

theorem sphereHeightCritical_injective : Injective sphereHeightCritical := by
  intro k l h
  fin_cases k <;> fin_cases l <;> simp_all [sphereHeightCritical]
  · exact edgeHeightAxis_ne_neg h.symm
  · exact edgeHeightAxis_ne_neg h

omit [Fintype E] in
theorem edgeMorseCritical_injective : Injective (edgeMorseCritical (E := E)) :=
  fun _ _ h ↦ funext fun e ↦ sphereHeightCritical_injective (congrFun h e)

private theorem height_contMDiff :
    ContMDiff (𝓡 2) 𝓘(ℝ) 2 (sphereHeight edgeHeightAxis : UnitSphere → ℝ) :=
  (isMorse_sphereHeight (n := 2) edgeHeightAxis).contMDiff.of_le (by simp)

/-- The edge product function is Morse in the product atlas of the edge brane. -/
theorem isMorse_edgeProductMorse : IsMorse (edgeModel E) (edgeProductMorse E) :=
  isMorse_piSum fun _ ↦ isMorse_sphereHeight edgeHeightAxis

/-- **The critical points of the edge product function are exactly the tuples `E → Fin 2`.** -/
theorem criticalPoints_edgeProductMorse :
    criticalPoints (edgeModel E) (edgeProductMorse E) = range (edgeMorseCritical (E := E)) := by
  ext p
  rw [edgeProductMorse, mem_criticalPoints_piSum_iff fun _ ↦ height_contMDiff]
  simp only [criticalPoints_sphereHeight, mem_insert_iff, mem_singleton_iff, mem_range]
  constructor
  · intro h
    refine ⟨fun e ↦ if p e = -edgeHeightAxis then 0 else 1, funext fun e ↦ ?_⟩
    rcases h e with h | h
    · simp [edgeMorseCritical, sphereHeightCritical, h, edgeHeightAxis_ne_neg]
    · simp [edgeMorseCritical, sphereHeightCritical, h]
  · rintro ⟨b, rfl⟩ e
    simp only [edgeMorseCritical, sphereHeightCritical]
    split_ifs <;> simp

/-- The generators of the edge product Morse complex: `E → Fin 2`. -/
def edgeCriticalEquiv : (E → Fin 2) ≃ criticalPoints (edgeModel E) (edgeProductMorse E) :=
  Equiv.ofBijective
    (fun b ↦ ⟨edgeMorseCritical b, criticalPoints_edgeProductMorse (E := E) ▸ mem_range_self b⟩)
    ⟨fun a b h ↦ edgeMorseCritical_injective (congrArg Subtype.val h), fun p ↦ by
      have hp : (p : E → UnitSphere) ∈ range (edgeMorseCritical (E := E)) := by
        rw [← criticalPoints_edgeProductMorse]
        exact p.2
      obtain ⟨b, hb⟩ := hp
      exact ⟨b, Subtype.ext hb⟩⟩

@[simp]
theorem edgeCriticalEquiv_apply (b : E → Fin 2) :
    (edgeCriticalEquiv b : E → UnitSphere) = edgeMorseCritical b :=
  rfl

/-- **The Morse index of the generator `b` is `∑ e, 2 b e`; in particular it is even.** -/
theorem manifoldMorseIndex_edgeMorseCritical (b : E → Fin 2) :
    manifoldMorseIndex (edgeModel E) (edgeProductMorse E) (edgeMorseCritical b) =
      ∑ e, 2 * (b e : ℕ) := by
  rw [edgeProductMorse, manifoldMorseIndex_piSum (fun _ ↦ height_contMDiff)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [edgeMorseCritical, sphereHeightCritical]
  rcases Fin.exists_fin_two.1 ⟨b e, rfl⟩ with h | h <;> rw [h] <;> simp

theorem even_manifoldMorseIndex_edgeMorseCritical (b : E → Fin 2) :
    Even (manifoldMorseIndex (edgeModel E) (edgeProductMorse E) (edgeMorseCritical b)) := by
  rw [manifoldMorseIndex_edgeMorseCritical, ← Finset.mul_sum]
  exact even_two_mul _

end Edge

end JainFirst.Unconditional.ProductModel
