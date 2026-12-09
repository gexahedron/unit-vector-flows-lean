module

public import JainFirst.Unconditional.Polygon.Spec.SelectedPair
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import all JainFirst.Floer.V4.Cards.GeneratorsDisjoint
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V4.PairExistence.RoundReference
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Named facts about `D⋆` requested by Gates 6 and 7

* Gate 7 R1 / R0 (pair level): on the four torus pairs `D⋆ a` carries the height pair itself,
  and its pair data depend on the labels only through `V2.decoration`
  (`selectedGeometry_pairData_torus_eq`). The seed coefficients `selectedSeed E` do not depend
  on labels at all.
* Gate 6 R2 (Hamiltonian level, v1.3): the vertex self pair Hamiltonian of `D⋆ a` is a constant
  plus the sum over vertices `v` of the factor Hamiltonians of `selectedVertexFactor G φ v` on
  `Fin 3 → UnitSphere`, read through `φ v` (`selectedGeometry_vertexSelf_hamiltonian`). Since v1.3
  the vertex self pair carries the selected vertex choice (the regular relative family), whose `J_t`
  is NOT block-diagonal; the v1.2 theorem `selectedGeometry_self_structure` (all self pairs `J₀`) is
  retired. The torus self pairs keep `J₀` (`selectedGeometry_torus_structure`).
-/

public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.Polygon

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Label" => Option V2.Label
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "Λ" => V5.Native.HamiltonianSeedParameters

/-! ### Gate 7: torus pairs -/

private theorem pair₀_eq_of_decoration_left {X X' : Label} (Y : Label)
    (h : V2.decoration X = V2.decoration X') : pair₀ X Y = pair₀ X' Y := by
  rcases X with _ | a <;> rcases X' with _ | a'
  · rfl
  · change V2.Label.torus = a' at h
    subst h
    rfl
  · change a = V2.Label.torus at h
    subst h
    rfl
  · change a = a' at h
    subst h
    rfl

private theorem pair₀_eq_of_decoration_right (X : Label) {Y Y' : Label}
    (h : V2.decoration Y = V2.decoration Y') : pair₀ X Y = pair₀ X Y' := by
  rcases Y with _ | b <;> rcases Y' with _ | b'
  · rfl
  · change V2.Label.torus = b' at h
    subst h
    rfl
  · change b = V2.Label.torus at h
    subst h
    rfl
  · change b = b' at h
    subst h
    rfl

/-- The height pair depends on the labels only through their decorations. -/
theorem roundGraphHeightPairData_eq_of_decoration {X X' Y Y' : Label}
    (hX : V2.decoration X = V2.decoration X') (hY : V2.decoration Y = V2.decoration Y') :
    pair₀ X Y = pair₀ X' Y' :=
  (pair₀_eq_of_decoration_left G φ Y hX).trans (pair₀_eq_of_decoration_right G φ X' hY)

/-- **Gate 7 R1**: on the four torus pairs `D⋆ a` carries the height pair. -/
theorem selectedGeometry_pairData_torus (a : Λ) {X Y : Label}
    (hX : V2.decoration X = .torus) (hY : V2.decoration Y = .torus) :
    (selectedGeometry G φ a).pairData X Y = pair₀ X Y := by
  rw [selectedGeometry_pairData, selectedPair_torus G φ hX hY]

/-- **Gate 7 R0 (pair level)**: the pair data of `D⋆ a` on torus pairs are one datum. -/
theorem selectedGeometry_pairData_torus_eq (a : Λ) {X Y X' Y' : Label}
    (hX : V2.decoration X = .torus) (hY : V2.decoration Y = .torus)
    (hX' : V2.decoration X' = .torus) (hY' : V2.decoration Y' = .torus) :
    (selectedGeometry G φ a).pairData X Y = (selectedGeometry G φ a).pairData X' Y' := by
  rw [selectedGeometry_pairData_torus G φ a hX hY, selectedGeometry_pairData_torus G φ a hX' hY']
  exact roundGraphHeightPairData_eq_of_decoration G φ (hX.trans hX'.symm) (hY.trans hY'.symm)

/-- On the four torus pairs `J_t = J₀` for every `t` (Gate 7 R1). -/
theorem selectedGeometry_torus_structure (a : Λ) {X Y : Label}
    (hX : V2.decoration X = .torus) (hY : V2.decoration Y = .torus) (t : ℝ)
    (x : Dart E → UnitSphere) :
    ((selectedGeometry G φ a).pairData X Y).complexStructure.tangentEndomorphism (t, x) =
      (potentialProductStructure (Dart E)).toEndomorphism x := by
  rw [selectedGeometry_pairData_torus G φ a hX hY]
  exact roundGraphHeightPairData_complexStructure G φ X Y t x

/-! ### Gate 6: the vertex self pair splits over the vertices -/

/-- The height Hamiltonian of every height pair is a constant plus the height sum with the
selected axes. -/
theorem roundGraphHeightPairData_hamiltonian_eq (X Y : Label) :
    ∃ c : ℝ, ∀ t x, (pair₀ X Y).hamiltonian (t, x) =
      c + sphereProductHeight (roundGraphHeightAxes G φ X Y) x := by
  classical
  by_cases h : ((V2.decoratedLabels G X) ∩ (V2.decoratedLabels G Y)).Nonempty
  · refine ⟨1 - sphereProductHeight (roundGraphHeightAxes G φ X Y)
      (roundGraphReferencePoint (E := E)), fun t x ↦ ?_⟩
    simp only [roundGraphHeightPairData, selectedStripData, h, ↓reduceIte]
    change sphereProductHeight _ x + (1 - sphereProductHeight _ _) = _
    ring
  · refine ⟨0, fun t x ↦ ?_⟩
    have hz := (roundGraphHeightPairData_zero_iff G φ X Y).2 h t x
    rw [hz, zero_add]
    have ha : roundGraphHeightAxes G φ X Y = 0 := by
      simp only [roundGraphHeightAxes, h, ↓reduceIte]
    rw [ha]
    simp [sphereProductHeight, sphereHeightComponent]

/-- The factor datum of a vertex `v` for the vertex self pair: the height pair data on
`Fin 3 → UnitSphere` with the axes of the three darts at `v` (read through `φ v`) and the
round product structure at every time. -/
def selectedVertexFactor (v : V) : StripData (sphereProductForm (Fin 3)) :=
  sphereHeightStripData (roundReferenceStripData (Fin 3))
    (fun i ↦ roundGraphHeightAxes G φ (some .vertex) (some .vertex) (φ v i).val)

/-- The factor structure is the round product structure at every time. -/
theorem selectedVertexFactor_structure (v : V) (t : ℝ) (y : Fin 3 → UnitSphere) :
    (selectedVertexFactor G φ v).complexStructure.tangentEndomorphism (t, y) =
      (potentialProductStructure (Fin 3)).toEndomorphism y := by
  unfold selectedVertexFactor
  rw [sphereHeightStripData_complexStructure]
  rfl

private theorem sum_darts_eq_sum_vertices (f : Dart E → ℝ) :
    ∑ d, f d = ∑ v, ∑ i : Fin 3, f (φ v i).val := by
  classical
  rw [← (Equiv.sigmaFiberEquiv G.vertex).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact ((φ v).sum_comp (fun d : G.Incident v ↦ f d.val)).symm

/-- **Gate 6 R2 (Hamiltonian)**: the vertex self pair Hamiltonian of `D⋆ a` is a constant plus
the sum over vertices of the factor Hamiltonians. -/
theorem selectedGeometry_vertexSelf_hamiltonian (a : Λ) :
    ∃ c : ℝ, ∀ t (x : Dart E → UnitSphere),
      ((selectedGeometry G φ a).pairData (some .vertex) (some .vertex)).hamiltonian (t, x) =
        c + ∑ v, (selectedVertexFactor G φ v).hamiltonian (t, fun i ↦ x (φ v i).val) := by
  obtain ⟨c, hc⟩ := roundGraphHeightPairData_hamiltonian_eq G φ (some .vertex) (some .vertex)
  refine ⟨c, fun t x ↦ ?_⟩
  rw [selectedGeometry_pairData, selectedPair_hamiltonian, hc t x]
  congr 1
  exact sum_darts_eq_sum_vertices G φ _

end JainFirst.Unconditional.Polygon
