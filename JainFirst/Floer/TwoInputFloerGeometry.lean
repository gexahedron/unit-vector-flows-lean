module

public import JainFirst.Floer.SecondInputSewingCompatibility
public import JainFirst.Floer.ExplicitPolygonExpansion
public import JainFirst.Floer.V4.TwoInputStableConsistency
public import JainFirst.Floer.StablePerturbationDescent
public import JainFirst.NativeInterface.V2.CommonOutputSewingSeparation
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-!
# One geometry assignment for the two quadrilateral sewings

The actual inverse charts select the two normalized parents. Their targets
are disjoint. An interior family completes the assignment on the normalized
interval, and the actual marked pullback gives the remaining representatives.
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer CommonOutputSewing

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

private theorem secondChart_positive (u : SewingParameters 1 0) (hu : SewingPositive u) :
    secondInputSewingChart u =
      secondInputParent (secondInputSewingRadius u) (secondInputSewingRadius_pos u hu)
        (secondInputSewingRadius_lt u) :=
  Subtype.ext (secondInputSewingChart_apply_of_positive u hu)

private theorem secondChart_inverse_positive {d : NormalizedDomain 3}
    (hd : d ∈ secondInputSewingChart.target) : SewingPositive (secondInputSewingChart.symm d) := by
  have h := secondInputSewingChart.map_target hd
  rwa [secondInputSewingChart_source] at h

private theorem transport_family_eq {A B : Type*} (f : A → B) (Q : B → Type*)
    (R : ∀ a, Q (f a)) {a b : A} (hab : a = b) (h : f a = f b) :
    h ▸ R a = R b := by
  subst b
  rfl

/-- The normalized quadrilateral datum uses the prescribed parents in their actual chart targets. -/
def twoInputNormalizedPolygonData (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (interior : ∀ d : NormalizedDomain 3, PolygonData d.val form)
    (d : NormalizedDomain 3) : PolygonData d.val form := by
  classical
  by_cases h₁ : d ∈ oneNodeSewingChart.target
  · let u := oneNodeSewingChart.symm d
    have hu : SewingPositive u := oneNodeSewingChart.map_target h₁
    have hD : oneNodeParentDomain u = d.val := congrArg Subtype.val (oneNodeSewingChart.right_inv h₁)
    exact hD ▸ twoInputFirstParentPolygonData P Z J hJ u hu
  · by_cases h₂ : d ∈ secondInputSewingChart.target
    · let u := secondInputSewingChart.symm d
      have hu := secondChart_inverse_positive h₂
      have hD : (secondInputParent (secondInputSewingRadius u) (secondInputSewingRadius_pos u hu)
        (secondInputSewingRadius_lt u)).val = d.val :=
        congrArg Subtype.val ((secondChart_positive u hu).symm.trans (secondInputSewingChart.right_inv h₂))
      exact hD ▸ secondInputParentPolygonData P Z J hJ (secondInputSewingRadius u)
        (secondInputSewingRadius_pos u hu) (secondInputSewingRadius_lt u) (secondInputSewingRadius_dilation u hu)
    · exact interior d

/-- The normalized construction is preserved at its literal representatives and descends to all marked domains. -/
def twoInputQuadrilateralPolygonData (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (interior : ∀ d : NormalizedDomain 3, PolygonData d.val form) (d : PolygonDomain 3) : PolygonData d form := by
  classical
  exact if hd : d ∈ NormalizedDomain 3 then
    twoInputNormalizedPolygonData P Z J hJ interior ⟨d, hd⟩
  else descendStablePolygonData (by decide : 2 ≤ 3) (twoInputNormalizedPolygonData P Z J hJ interior) d

@[simp] theorem twoInputQuadrilateralPolygonData_normalized (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (interior : ∀ d : NormalizedDomain 3, PolygonData d.val form) (d : NormalizedDomain 3) :
    twoInputQuadrilateralPolygonData P Z J hJ interior d.val =
      twoInputNormalizedPolygonData P Z J hJ interior d := by
  classical
  rw [twoInputQuadrilateralPolygonData, dite_eq_left d.property]

theorem twoInputQuadrilateralPolygonData_first (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (interior : ∀ d : NormalizedDomain 3, PolygonData d.val form)
    (u : SewingParameters 1 0) (hu : SewingPositive u) :
    twoInputQuadrilateralPolygonData P Z J hJ interior (oneNodeParentDomain u) =
      twoInputFirstParentPolygonData P Z J hJ u hu := by
  classical
  change twoInputQuadrilateralPolygonData P Z J hJ interior (oneNodeSewingChart u).val = _
  rw [twoInputQuadrilateralPolygonData_normalized]
  unfold twoInputNormalizedPolygonData
  rw [dite_eq_left (oneNodeSewingChart.map_source hu)]
  let w₁ : {w : SewingParameters 1 0 // SewingPositive w} :=
    ⟨oneNodeSewingChart.symm (oneNodeSewingChart u), oneNodeSewingChart.map_target (oneNodeSewingChart.map_source hu)⟩
  let w₂ : {w : SewingParameters 1 0 // SewingPositive w} := ⟨u, hu⟩
  have he : w₁ = w₂ := Subtype.ext (show w₁.val = w₂.val from oneNodeSewingChart.left_inv hu)
  exact transport_family_eq (fun w : {u : SewingParameters 1 0 // SewingPositive u} ↦ oneNodeParentDomain w.1)
    (fun d ↦ PolygonData d form) (fun w ↦ twoInputFirstParentPolygonData P Z J hJ w.1 w.2)
    he _

theorem twoInputQuadrilateralPolygonData_second (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (interior : ∀ d : NormalizedDomain 3, PolygonData d.val form)
    (u : SewingParameters 1 0) (hu : SewingPositive u) :
    twoInputQuadrilateralPolygonData P Z J hJ interior
        (secondInputParent (secondInputSewingRadius u) (secondInputSewingRadius_pos u hu)
          (secondInputSewingRadius_lt u)).val =
      secondInputParentPolygonData P Z J hJ (secondInputSewingRadius u)
        (secondInputSewingRadius_pos u hu) (secondInputSewingRadius_lt u) (secondInputSewingRadius_dilation u hu) := by
  classical
  let d := secondInputParent (secondInputSewingRadius u) (secondInputSewingRadius_pos u hu)
    (secondInputSewingRadius_lt u)
  have he : secondInputSewingChart u = d := secondChart_positive u hu
  have hs : u ∈ secondInputSewingChart.source := by
    rw [secondInputSewingChart_source]
    exact hu
  have ht : d ∈ secondInputSewingChart.target := he ▸ secondInputSewingChart.map_source hs
  have hf : d ∉ oneNodeSewingChart.target :=
    fun h ↦ (Set.disjoint_left.mp firstSecondSewingChart_targets_disjoint) h ht
  change twoInputQuadrilateralPolygonData P Z J hJ interior d.val = _
  rw [twoInputQuadrilateralPolygonData_normalized]
  unfold twoInputNormalizedPolygonData
  rw [dite_eq_right hf, dite_eq_left ht]
  have hi : secondInputSewingChart.symm d = u := he ▸ secondInputSewingChart.left_inv hs
  let w₁ : {w : SewingParameters 1 0 // SewingPositive w} :=
    ⟨secondInputSewingChart.symm d, secondChart_inverse_positive ht⟩
  let w₂ : {w : SewingParameters 1 0 // SewingPositive w} := ⟨u, hu⟩
  have hw : w₁ = w₂ := Subtype.ext (show w₁.val = w₂.val from hi)
  exact transport_family_eq
    (fun w : {u : SewingParameters 1 0 // SewingPositive u} ↦
      (secondInputParent (secondInputSewingRadius w.1) (secondInputSewingRadius_pos w.1 w.2)
        (secondInputSewingRadius_lt w.1)).val)
    (fun d ↦ PolygonData d form)
    (fun w ↦ secondInputParentPolygonData P Z J hJ (secondInputSewingRadius w.1)
      (secondInputSewingRadius_pos w.1 w.2) (secondInputSewingRadius_lt w.1) (secondInputSewingRadius_dilation w.1 w.2))
    hw _

/-- The marked triangle data and the two quadrilateral charts belong to one polygon family. -/
def twoInputPolygonFamily (P : O → O → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (interior : ∀ (_X : Fin 4 → O) (d : NormalizedDomain 3), PolygonData d.val form) :
    ∀ (n : ℕ) (_X : Fin (n + 1) → O) (d : PolygonDomain n), PolygonData d form
  | 0, X, d => StableEndHamiltonians.stablePolygonData d (pathStripData P X) J hJ
  | 1, X, d => UnaryStrip.polygonData (P (X 0) (X 1)) d
  | 2, X, d => V4.sharedTrianglePolygonData P X J hJ d
  | 3, X, d => twoInputQuadrilateralPolygonData P X J hJ (interior X) d
  | _n + 4, X, d => StableEndHamiltonians.stablePolygonData d (pathStripData P X) J hJ

/-- A single geometry carries the prescribed pair data, both sewn parents, the shared triangles,
and the explicit expansions of those exact polygon data. -/
def twoInputFloerGeometry (P : O → O → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
    (interior : ∀ (_X : Fin 4 → O) (d : NormalizedDomain 3), PolygonData d.val form) :
    FloerGeometry (form := form) L where
  pairData := P
  polygonData := twoInputPolygonFamily P J hJ interior
  expand n X d := explicitPolygonExpansion (twoInputPolygonFamily P J hJ interior n X d)
  degree := degree

@[simp] theorem twoInputFloerGeometry_pairData (P : O → O → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
    (interior : ∀ (_X : Fin 4 → O) (d : NormalizedDomain 3), PolygonData d.val form) :
    (twoInputFloerGeometry P J hJ degree interior).pairData = P := by
  unfold twoInputFloerGeometry
  rfl

@[simp] theorem twoInputFloerGeometry_triangle (P : O → O → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
    (interior : ∀ (_X : Fin 4 → O) (d : NormalizedDomain 3), PolygonData d.val form)
    (X : Fin 3 → O) (d : PolygonDomain 2) :
    (twoInputFloerGeometry P J hJ degree interior).polygonData 2 X d = V4.sharedTrianglePolygonData P X J hJ d := by
  unfold twoInputFloerGeometry twoInputPolygonFamily
  rfl

theorem twoInputFloerGeometry_firstParent (P : O → O → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
    (interior : ∀ (_X : Fin 4 → O) (d : NormalizedDomain 3), PolygonData d.val form)
    (Z : Fin 4 → O) (u : SewingParameters 1 0) (hu : SewingPositive u) :
    (twoInputFloerGeometry P J hJ degree interior).polygonData 3 Z (oneNodeParentDomain u) =
      twoInputFirstParentPolygonData P Z J hJ u hu := by
  unfold twoInputFloerGeometry twoInputPolygonFamily
  exact twoInputQuadrilateralPolygonData_first P Z J hJ (interior Z) u hu

theorem twoInputFloerGeometry_secondParent (P : O → O → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
    (interior : ∀ (_X : Fin 4 → O) (d : NormalizedDomain 3), PolygonData d.val form)
    (Z : Fin 4 → O) (u : SewingParameters 1 0) (hu : SewingPositive u) :
    (twoInputFloerGeometry P J hJ degree interior).polygonData 3 Z
        (secondInputParent (secondInputSewingRadius u) (secondInputSewingRadius_pos u hu)
          (secondInputSewingRadius_lt u)).val =
      secondInputParentPolygonData P Z J hJ (secondInputSewingRadius u)
        (secondInputSewingRadius_pos u hu) (secondInputSewingRadius_lt u) (secondInputSewingRadius_dilation u hu) := by
  unfold twoInputFloerGeometry twoInputPolygonFamily
  exact twoInputQuadrilateralPolygonData_second P Z J hJ (interior Z) u hu

/-- Both actual first-input component patches have the frozen sewing compatibility on this geometry. -/
theorem twoInputFloerGeometry_firstSewing (P : O → O → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
    (interior : ∀ (_X : Fin 4 → O) (d : NormalizedDomain 3), PolygonData d.val form)
    (X Y : Fin 3 → O) (hleft : X 0 = Y 0) (hright : X 1 = Y 2) (i : Fin 2) :
    SewingCompatible (twoInputFloerGeometry P J hJ degree interior) (oneNodeSewingPatch X Y i) := by
  refine twoInputFirstSewingCompatible_of_data _ P X Y hleft hright J hJ i ?_
    (fun u hu ↦ twoInputFloerGeometry_firstParent P J hJ degree interior _ u hu)
  rw [twoInputFloerGeometry_triangle, V4.sharedTrianglePolygonData_normalized]

/-- Both actual repaired second-input component patches have the frozen sewing compatibility
on the same geometry and use the same triangles. -/
theorem twoInputFloerGeometry_secondSewing (P : O → O → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
    (interior : ∀ (_X : Fin 4 → O) (d : NormalizedDomain 3), PolygonData d.val form)
    (X Y : Fin 3 → O) (hleft : X 1 = Y 0) (hright : X 2 = Y 2) (i : Fin 2) :
    SewingCompatible (twoInputFloerGeometry P J hJ degree interior) (secondInputSewingPatch X Y i) := by
  refine secondInputSewingCompatible_of_data _ P X Y hleft hright J hJ i ?_
    (fun u hu ↦ twoInputFloerGeometry_secondParent P J hJ degree interior _ u hu)
  rw [twoInputFloerGeometry_triangle, V4.sharedTrianglePolygonData_normalized]

end JainFirst.NativeInterface.V2
