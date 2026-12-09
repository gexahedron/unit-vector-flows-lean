module

public import JainFirst.Floer.V4.Cards.Algebra2SourceCoefficients
public import JainFirst.Floer.Cards.ClassInvariant3
import all JainFirst.Floer.V4.Cards.Algebra2SourceCoefficients
import all JainFirst.Floer.Cards.ClassInvariant3
import all JainFirst.Floer.Cards.ClassInvariant2Map
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.NormalizedPolygonClass
import all JainFirst.Floer.ChordReversalChains
import all JainFirst.Floer.PolygonFilling
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.V3.CurvedInsertions
import all Mathlib.Topology.Homeomorph.Quotient

/-!
# Naturality of literal pullback counts

Relabelling the same geometric datum preserves configurations, their quotient topology,
and isolated points. Class invariance removes the apparent extra condition in the
classwise quotient, even when the function on labels is not injective. Pushing the
actual class counts forward therefore gives precisely the original restricted counts.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V4.AlgebraFunctor

variable {E H M O P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  (j : P → O)

private theorem sideLabels_comp {n : ℕ} (X : Fin (n + 1) → P) :
    FloerGeometry.sideLabels (j ∘ X) = j ∘ FloerGeometry.sideLabels X := by
  funext i
  refine Fin.cases ?_ (fun a ↦ ?_) i <;> rfl

private def filledCongr {n : ℕ} {d : PolygonDomain n} {A B : Fin (n + 1) → Set M}
    {aux : PolygonData d form} {exp : PolygonExpansion aux}
    {chord : Fin (n + 1) → C(ChordInterval, M)} (h : A = B)
    (u : FilledPolygon exp A chord) : FilledPolygon exp B chord where
  solution := { u.solution with onSide := fun i ↦ h ▸ u.solution.onSide i }
  map := u.map
  map_eq := u.map_eq
  map_side := fun i t ↦ h ▸ u.map_side i t
  map_end := u.map_end

private theorem filledCongr_class {n : ℕ} {d : PolygonDomain n}
    {aux : PolygonData d form} {exp : PolygonExpansion aux}
    {chord : Fin (n + 1) → C(ChordInterval, M)}
    (a b : Fin (n + 1) → O) (h : a = b)
    (u : FilledPolygon exp (L ∘ a) chord) :
    (filledCongr (congrArg (fun c ↦ L ∘ c) h) u).polygonClassWithLabels L b =
      u.polygonClassWithLabels L a := by
  subst b
  rfl

private theorem filled_pullback_class {n : ℕ} {d : PolygonDomain n}
    {aux : PolygonData d form} {exp : PolygonExpansion aux}
    {chord : Fin (n + 1) → C(ChordInterval, M)} (a : Fin (n + 1) → P)
    (u : FilledPolygon exp ((L ∘ j) ∘ a) chord) :
    V3.pullbackClassMap j (u.polygonClassWithLabels (L ∘ j) a) =
      u.polygonClassWithLabels L (j ∘ a) := by
  unfold V3.pullbackClassMap FilledPolygon.polygonClassWithLabels
  change PolygonClass.map (L ∘ j) L (𝟙 (TopCat.of M)) j (fun _ _ h ↦ h) _ = _
  rw [PolygonClass.map_ofChains]
  congr 1
  · simp [SSet.chainComplexMap]
  · simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [PolygonClass.labelledMap_side]
    congr 1
    change (SSet.chainComplexMap (TopCat.toSSet.map (𝟙 (TopCat.of (L (j (a i))))))
      (ModuleCat.of ℤ ℤ)).f 1 _ = _
    simp [SSet.chainComplexMap]

variable {n : ℕ} (X : Fin (n + 1) → P)
  (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ)))
  (z : D.Generators (j (X 0)) (j (X (Fin.last n))))

private def configurationForward (u : (V2.pullbackGeometry D j).Configurations X x z) :
    D.Configurations (j ∘ X) x z :=
  ⟨⟨u.val.1, filledCongr
    (congrArg (fun a ↦ L ∘ a) (sideLabels_comp j X).symm) u.val.2⟩, u.property⟩

private def configurationBackward (u : D.Configurations (j ∘ X) x z) :
    (V2.pullbackGeometry D j).Configurations X x z :=
  ⟨⟨u.val.1, filledCongr
    (congrArg (fun a ↦ L ∘ a) (sideLabels_comp j X)) u.val.2⟩, u.property⟩

/-- Literal pullback configurations have the same marked domains and compactified maps. -/
def pullbackConfigurationsHomeomorph :
    (V2.pullbackGeometry D j).Configurations X x z ≃ₜ D.Configurations (j ∘ X) x z where
  toFun := configurationForward D j X x z
  invFun := configurationBackward D j X x z
  left_inv u := by cases u with | mk u h => cases u with | mk d u => cases u; rfl
  right_inv u := by cases u with | mk u h => cases u with | mk d u => cases u; rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_induced_dom

/-- Pushing the source class of an actual configuration forward gives its ambient class. -/
theorem pullback_configurationClass (u : (V2.pullbackGeometry D j).Configurations X x z) :
    V3.pullbackClassMap j ((V2.pullbackGeometry D j).configurationClass X x z u) =
      D.configurationClass (j ∘ X) x z (pullbackConfigurationsHomeomorph D j X x z u) := by
  simp only [FloerGeometry.configurationClass,
    FilledPolygon.normalizedPolygonClassWithLabels, map_sub]
  rw [filled_pullback_class]
  apply congrArg₂ (· - ·)
  · exact (filledCongr_class (j ∘ FloerGeometry.sideLabels X)
      (FloerGeometry.sideLabels (j ∘ X)) (sideLabels_comp j X).symm u.val.2).symm
  · change PolygonClass.map (L ∘ j) L (𝟙 (TopCat.of M)) j (fun _ _ h ↦ h)
      (outputReversalClass (L ∘ j) z.val) = outputReversalClass L z.val
    simpa using outputReversalClass_map (L ∘ j) L (𝟙 (TopCat.of M)) j
      (fun _ _ h ↦ h) z.val

private theorem configuration_rel_iff (u v : (V2.pullbackGeometry D j).Configurations X x z) :
    (V2.pullbackGeometry D j).configurationSetoid X x z u v ↔
      D.configurationSetoid (j ∘ X) x z
        (pullbackConfigurationsHomeomorph D j X x z u)
        (pullbackConfigurationsHomeomorph D j X x z v) := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    exact D.classInvariant n (j ∘ X) x z _ _ h.1
  · intro h
    refine ⟨h.1, ?_⟩
    exact (V2.pullbackGeometry D j).classInvariant n X x z u v h.1

/-- Relabelling induces a homeomorphism of the actual classwise quotient moduli. -/
def pullbackModuliHomeomorph :
    (V2.pullbackGeometry D j).Moduli X x z ≃ₜ D.Moduli (j ∘ X) x z :=
  Homeomorph.Quotient.congr (pullbackConfigurationsHomeomorph D j X x z)
    (configuration_rel_iff D j X x z)

/-- The quotient homeomorphism respects the actual integral class map. -/
theorem pullback_moduliClass (u : (V2.pullbackGeometry D j).Moduli X x z) :
    V3.pullbackClassMap j ((V2.pullbackGeometry D j).moduliClass X x z u) =
      D.moduliClass (j ∘ X) x z (pullbackModuliHomeomorph D j X x z u) := by
  induction u using Quotient.inductionOn with
  | h u => exact pullback_configurationClass D j X x z u

/-- Isolated quotient points correspond under literal pullback, without regularity assumptions. -/
def pullbackRigidEquiv :
    (V2.pullbackGeometry D j).Rigid X x z ≃ D.Rigid (j ∘ X) x z :=
  (pullbackModuliHomeomorph D j X x z).toEquiv.subtypeEquiv fun u ↦ by
    change IsOpen ({u} : Set _) ↔ IsOpen ({pullbackModuliHomeomorph D j X x z u} : Set _)
    rw [← (pullbackModuliHomeomorph D j X x z).isOpen_image, image_singleton]

variable (fR : V3.PositiveRigidFiniteness D)
  (fSource : V3.PositiveRigidFiniteness (V2.pullbackGeometry D j))

/-- Ambient positive rigid-fibre finiteness supplies the literal pullback witness as well. -/
theorem positiveRigidFiniteness_pullback (hfinite : V3.PositiveRigidFiniteness D) :
    V3.PositiveRigidFiniteness (V2.pullbackGeometry D j) := by
  intro n X x z
  let := hfinite n (j ∘ X) x z
  exact Finite.of_equiv (D.Rigid (j ∘ X) x z) (pullbackRigidEquiv D j X x z).symm

/-- Pushforward of literal positive class counts is the original count with restricted labels. -/
theorem positiveClassCounts_pullback :
    AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (V3.pullbackClassMap j)
        ((V3.positiveClassCounts (V2.pullbackGeometry D j) fSource).coeff n X x z) =
      (V3.positiveClassCounts D fR).coeff n (j ∘ X) x z := by
  cases n with
  | zero => exact map_zero _
  | succ n =>
    let := fR n (j ∘ X) x z
    let := fSource n X x z
    let := Fintype.ofFinite ((V2.pullbackGeometry D j).Rigid X x z)
    let := Fintype.ofFinite (D.Rigid (j ∘ X) x z)
    change AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (V3.pullbackClassMap j)
      (modTwoClassCount _) = modTwoClassCount _
    simp only [modTwoClassCount, map_sum, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single]
    apply Fintype.sum_equiv (pullbackRigidEquiv D j X x z)
    intro u
    congr 1
    exact pullback_moduliClass D j X x z u.val

end JainFirst.Floer.V4.AlgebraFunctor
