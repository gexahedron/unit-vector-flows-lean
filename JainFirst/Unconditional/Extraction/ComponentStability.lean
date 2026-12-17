module

public import JainFirst.NativeInterface.V2.Boundary
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism
import all JainFirst.NativeInterface.V2.Boundary
import JainFirst.Floer.V4.RelativeRescaling

/-!
# Gate 3, package G3-F0: finite stabilizers of components with three special points

The validity predicate `NativeInterface.V2.FullBuildingData.Valid` requires every component
of a full building to have a finite group of actual automorphisms
(`NativeInterface.V2.ComponentAutomorphisms`). Every such automorphism is a biholomorphism of
the Riemann sphere fixing all chord punctures and all node marks of the component. When at
least three distinct points are fixed, the TauCeti Möbius rigidity theorem
`Diffeomorph.fixingSubgroup_eq_bot_of_two_lt_encard` leaves only the identity.

Consequences proved here, for every geometry:

* `finite_componentAutomorphisms_of_injective`: three or more distinct fixed special points
  give a finite stabilizer;
* `finite_main_automorphisms`: every main component of arity at least two (at least three
  chord punctures) has a finite stabilizer, for any node marks;
* `finite_main_automorphisms_of_mark`: a unary main component with one node mark on its
  surface (the stationary strip of a stationary-bubble face) has a finite stabilizer.

The analytic case left open is a unary main component with no node mark (a nonstationary
strip in a broken face or an interior point): its finiteness needs the energy argument of
package G3-F1 (see STATE.md).
-/

public noncomputable section

open Function Set TauCeti JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction

open JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- The fixed special points of a component: its chord punctures and its node marks. -/
def specialPoints (endPoint : ℕ → Option (OnePoint ℂ)) (marks : List (OnePoint ℂ)) :
    Set (OnePoint ℂ) :=
  {p | ∃ i, endPoint i = some p} ∪ {p | p ∈ marks}

omit [IsManifold I ∞ M] in
/-- Every actual component automorphism fixes all chord punctures and node marks. -/
theorem componentAutomorphisms_subset_fixing (source : Set (OnePoint ℂ))
    (map : OnePoint ℂ → M) (side : O → Set (OnePoint ℂ))
    (endPoint : ℕ → Option (OnePoint ℂ)) (marks : List (OnePoint ℂ)) (K : ℂ → ℂ → M → ℝ)
    (Q : OnePoint ℂ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x) :
    ComponentAutomorphisms source map side endPoint marks K Q ⊆
      (Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := ∞) (specialPoints endPoint marks) :
        Set (OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)) := by
  intro r hr
  obtain ⟨-, -, -, hend, hmarks, -⟩ := hr
  refine Diffeomorph.mem_fixingSubgroup_of_forall fun p hp ↦ ?_
  rcases hp with ⟨i, hi⟩ | hp
  · exact hend i p hi
  · exact hmarks p hp

omit [IsManifold I ∞ M] in
/-- More than two fixed special points leave only the identity automorphism. -/
theorem finite_componentAutomorphisms_of_two_lt_encard (source : Set (OnePoint ℂ))
    (map : OnePoint ℂ → M) (side : O → Set (OnePoint ℂ))
    (endPoint : ℕ → Option (OnePoint ℂ)) (marks : List (OnePoint ℂ)) (K : ℂ → ℂ → M → ℝ)
    (Q : OnePoint ℂ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x)
    (h : 2 < (specialPoints endPoint marks).encard) :
    Finite (ComponentAutomorphisms source map side endPoint marks K Q) := by
  have hbot := Diffeomorph.fixingSubgroup_eq_bot_of_two_lt_encard
    (Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞) (by simp) h
  have hsub : ComponentAutomorphisms source map side endPoint marks K Q ⊆
      {Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞} := by
    intro r hr
    have hmem := componentAutomorphisms_subset_fixing source map side endPoint marks K Q hr
    rw [SetLike.mem_coe, hbot, Subgroup.mem_bot] at hmem
    exact hmem
  exact ((Set.finite_singleton _).subset hsub).to_subtype

omit [IsManifold I ∞ M] in
/-- Finitely many distinct special points indexed injectively, at least three of them,
give a finite stabilizer. -/
theorem finite_componentAutomorphisms_of_injective (source : Set (OnePoint ℂ))
    (map : OnePoint ℂ → M) (side : O → Set (OnePoint ℂ))
    (endPoint : ℕ → Option (OnePoint ℂ)) (marks : List (OnePoint ℂ)) (K : ℂ → ℂ → M → ℝ)
    (Q : OnePoint ℂ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x)
    {k : ℕ} (hk : 3 ≤ k) (pts : Fin k → OnePoint ℂ) (hinj : Injective pts)
    (hpts : ∀ i, pts i ∈ specialPoints endPoint marks) :
    Finite (ComponentAutomorphisms source map side endPoint marks K Q) := by
  apply finite_componentAutomorphisms_of_two_lt_encard
  have hle : (range pts).encard ≤ (specialPoints endPoint marks).encard :=
    Set.encard_le_encard (range_subset_iff.mpr hpts)
  rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hle
  refine lt_of_lt_of_le ?_ hle
  exact_mod_cast (show 2 < k by omega)

/-- The compactified chord punctures of a polygon domain are distinct points of the sphere. -/
theorem onePoint_puncture_injective {n : ℕ} (d : PolygonDomain n) :
    Injective (fun i : Fin (n + 1) ↦ (d.puncture i : OnePoint ℂ)) :=
  OnePoint.coe_injective.comp (V4.polygonDomain_puncture_injective d)

variable (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)

/-- Each chord puncture of a main component is one of its end points. -/
theorem main_puncture_mem_specialPoints {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (d : NativeInterface.Domain n)
    (u : Floer.FilledPolygon (D.expand n X d) (L ∘ Floer.FloerGeometry.sideLabels X)
      (D.endPaths X x z)) (marks : List (OnePoint ℂ)) (i : Fin (n + 1)) :
    (d.puncture i : OnePoint ℂ) ∈
      specialPoints ((BuildingComponent.main n X x z d u : BuildingComponent D J).endPoint D J)
        marks := by
  refine Or.inl ⟨i.val, ?_⟩
  simp [BuildingComponent.endPoint, i.isLt]

/-- G3-F0: a main component of arity at least two has a finite stabilizer, whatever its
node marks. -/
theorem finite_main_automorphisms {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (d : NativeInterface.Domain n)
    (u : Floer.FilledPolygon (D.expand n X d) (L ∘ Floer.FloerGeometry.sideLabels X)
      (D.endPaths X x z)) (marks : List (OnePoint ℂ)) :
    let c : BuildingComponent D J := .main n X x z d u
    Finite (ComponentAutomorphisms (c.source D J) (c.map D J) (c.side D J) (c.endPoint D J)
      marks (c.oneForm D J) (c.structure D J)) := by
  intro c
  exact finite_componentAutomorphisms_of_injective _ _ _ _ _ _ _ (k := n + 1) (by omega)
    _ (onePoint_puncture_injective d) (main_puncture_mem_specialPoints D J X x z d u marks)

/-- G3-F0: a unary main component with a node mark on its surface (a stationary strip
carrying a disc) has a finite stabilizer. -/
theorem finite_main_automorphisms_of_mark (X : Fin 2 → O)
    (x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last 1))) (d : NativeInterface.Domain 1)
    (u : Floer.FilledPolygon (D.expand 1 X d) (L ∘ Floer.FloerGeometry.sideLabels X)
      (D.endPaths X x z)) (marks : List (OnePoint ℂ)) {w : ℂ} (hw : w ∈ d.surface)
    (hmark : (w : OnePoint ℂ) ∈ marks) :
    let c : BuildingComponent D J := .main 1 X x z d u
    Finite (ComponentAutomorphisms (c.source D J) (c.map D J) (c.side D J) (c.endPoint D J)
      marks (c.oneForm D J) (c.structure D J)) := by
  intro c
  let pts : Fin 3 → OnePoint ℂ := ![(d.puncture 0 : OnePoint ℂ), (d.puncture 1 : OnePoint ℂ),
    (w : OnePoint ℂ)]
  have hw0 : w ≠ d.puncture 0 := fun h ↦ hw.2 ⟨0, h.symm⟩
  have hw1 : w ≠ d.puncture 1 := fun h ↦ hw.2 ⟨1, h.symm⟩
  have h01 : d.puncture 0 ≠ d.puncture 1 :=
    (V4.polygonDomain_puncture_injective d).ne (by decide)
  have hinj : Injective pts := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [pts, eq_comm]
  refine finite_componentAutomorphisms_of_injective _ _ _ _ _ _ _ (le_refl 3) pts hinj ?_
  intro i
  fin_cases i
  · exact main_puncture_mem_specialPoints D J X x z d u marks 0
  · exact main_puncture_mem_specialPoints D J X x z d u marks 1
  · exact Or.inr hmark

end JainFirst.Unconditional.Extraction
