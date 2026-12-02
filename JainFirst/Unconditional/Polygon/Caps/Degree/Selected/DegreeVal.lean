module

public import JainFirst.Unconditional.Polygon.Caps.CapOrientation
public import JainFirst.Unconditional.Polygon.Centre.SeedDegree
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordDegree
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Unconditional.Polygon.Spec.SelectedPair

/-!
# The degree of a selected generator depends only on its path (node `cap-degree`, C0)

The degree of the selected geometry `D⋆ a` (`selectedDegree`, the oriented-intersection grading
`roundGraphRelativeChordGeometricDegree` of Seidel, §12a) is read on the reference height pair, so it depends on a chord
only through its path.

* `FloerGeometry_degree_eq_of_heq`: the degree of a geometry with given pair data and degree assignment;
* `roundGraphRelativeChordGeometricDegree_congr`: chords with the same path have the same degree;
* `roundGraphRelativeChordGeometricDegree_of_isEmpty`: for `Dart Eg` empty every degree is `0`;
* **`selectedGeometry_degree_eq_relative`**: `(D⋆ a).degree X Y k` is the geometric degree of the path of `k`.
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff ENNReal Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis

section Generic

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- A Floer geometry with pair data `P` whose degree is heterogeneously equal to `deg` assigns to a chord the
`deg`-degree of the same path. -/
theorem FloerGeometry_degree_eq_of_heq {S : FloerGeometry (form := form) L} {P : O → O → StripData form}
    {deg : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2} (hP : S.pairData = P)
    (hd : HEq S.degree deg) (X Y : O) (k : S.Generators X Y) :
    S.degree X Y k = deg X Y ⟨k.val, hP ▸ k.property⟩ := by
  obtain ⟨P', pd, ex, deg'⟩ := S
  dsimp only at hP hd k ⊢
  subst hP
  obtain rfl := eq_of_heq hd
  rfl

end Generic

section Congr

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] (G : Graph Vg Eg) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (X Y : Option V2.Label)

/-- **C0.** The geometric degree of a chord of a pair with the reference height Hamiltonian depends only on the
path of the chord. -/
theorem roundGraphRelativeChordGeometricDegree_congr
    {pair₁ pair₂ : StripData (I := sphereProductModel (Dart Eg)) (sphereProductForm (Dart Eg))}
    (hH₁ : pair₁.hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (hH₂ : pair₂.hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (g₁ : HamiltonianChord pair₁ (V2.decoratedLabels G X) (V2.decoratedLabels G Y))
    (g₂ : HamiltonianChord pair₂ (V2.decoratedLabels G X) (V2.decoratedLabels G Y)) (h : g₁.val = g₂.val) :
    roundGraphRelativeChordGeometricDegree G φ X Y pair₁ hH₁ g₁ =
      roundGraphRelativeChordGeometricDegree G φ X Y pair₂ hH₂ g₂ := by
  unfold roundGraphRelativeChordGeometricDegree
  congr 1
  exact Subtype.ext h

/-- For `Dart Eg` empty every geometric degree is `0`. -/
theorem roundGraphRelativeChordGeometricDegree_of_isEmpty [IsEmpty (Dart Eg)]
    {pair : StripData (I := sphereProductModel (Dart Eg)) (sphereProductForm (Dart Eg))}
    (hH : pair.hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (g : HamiltonianChord pair (V2.decoratedLabels G X) (V2.decoratedLabels G Y)) :
    roundGraphRelativeChordGeometricDegree G φ X Y pair hH g = 0 := by
  unfold roundGraphRelativeChordGeometricDegree roundGraphHeightChordGeometricDegree
  have hne : ¬ Nonempty (Dart Eg) := not_nonempty_iff.mpr inferInstance
  simp only [hne, ↓reduceDIte]

end Congr

section Selected

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label

variable {a : Λ}

/-- The degree of the selected geometry is the geometric degree of the same path (any seed parameter). -/
theorem selectedGeometry_degree_eq_relative (X Y : Label) (k : (selectedGeometry G φ a).Generators X Y) :
    (selectedGeometry G φ a).degree X Y k =
      roundGraphRelativeChordGeometricDegree G φ X Y (selectedPair G φ X Y) (selectedPair_hamiltonian G φ X Y)
        ⟨k.val, selectedGeometry_pairData G φ a ▸ k.property⟩ :=
  FloerGeometry_degree_eq_of_heq (selectedGeometry_pairData G φ a)
    ((Centre.selectedGeometry_degree_heq G φ a).trans HEq.rfl) X Y k

end Selected

end JainFirst.Unconditional.Polygon.Caps.Degree
