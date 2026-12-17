module

public import JainFirst.Floer.ConsecutiveBlockFloerGeometry
public import JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
public import JainFirst.Floer.V2.Perturbations
public import JainFirst.Floer.UnaryStripPolygonSolution
public import JainFirst.NativeInterface.V2.UnitBoundary
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.UnaryStripPolygonSolution
import all JainFirst.NativeInterface.V2.UnitBoundary
import all JainFirst.Floer.GeometricCounts

/-! Exact original unary data of the same selected graph polygon family. -/

public noncomputable section

open Function TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- The original unary polygon datum together with its actual expansion. -/
def unaryMarkedData (D : FloerGeometry (form := form) L) (X : Fin 2 → O) (d : PolygonDomain 1) :
    Σ Q : PolygonData d form, PolygonExpansion Q :=
  ⟨D.polygonData 1 X d, D.expand 1 X d⟩

variable [FiniteDimensional ℝ E]
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M)
  (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2)

/-- The same block geometry uses the literal unary perturbation and explicit
expansion on every original marked unary domain. -/
theorem blockFloerGeometry_unaryMarkedData (X : Fin 2 → O) (d : PolygonDomain 1) :
    unaryMarkedData (blockFloerGeometry P J hJ degree) X d =
      ⟨UnaryStrip.polygonData (P (X 0) (X 1)) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (P (X 0) (X 1)) d)⟩ := by
  unfold unaryMarkedData blockFloerGeometry blockPolygonFamily
  rfl

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  (η : ℕ → A → ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ r v, ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
    (fun p : A × ℂ × M ↦ η r p.1 p.2.1 p.2.2 v))

omit [FiniteDimensional ℝ E] in
/-- Stable Hamiltonian seeds leave both fields of the unary datum fixed. -/
theorem blockSeedParameterGeometry_unaryMarkedData (D : FloerGeometry (form := form) L)
    (a : A) (X : Fin 2 → O) (d : PolygonDomain 1) :
    unaryMarkedData (blockSeedParameterGeometry η hη D a) X d = unaryMarkedData D X d := by
  unfold unaryMarkedData blockSeedParameterGeometry blockSeedFamilyFloerGeometry
  rfl

omit [FiniteDimensional ℝ E] in
/-- Pullback along the actual source label inclusion reads the same unary datum. -/
theorem pullbackGeometry_unaryMarkedData {O' : Type} (D : FloerGeometry (form := form) L)
    (f : O' → O) (X : Fin 2 → O') (d : PolygonDomain 1) :
    unaryMarkedData (Floer.V2.pullbackGeometry D f) X d = unaryMarkedData D (f ∘ X) d := by
  unfold unaryMarkedData Floer.V2.pullbackGeometry
  rfl

/-- The source pullback of the same seeded block family uses this literal
unary pair and its explicit expansion, with any value of the stable parameter. -/
theorem blockSeedPullbackGeometry_unaryMarkedData {O' : Type} (f : O' → O)
    (a b : O') (parameter : A) (d : PolygonDomain 1) :
    unaryMarkedData (Floer.V2.pullbackGeometry
      (blockSeedParameterGeometry η hη (blockFloerGeometry P J hJ degree) parameter) f) ![a,b] d =
      ⟨UnaryStrip.polygonData (P (f a) (f b)) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (P (f a) (f b)) d)⟩ := by
  rw [pullbackGeometry_unaryMarkedData, blockSeedParameterGeometry_unaryMarkedData,
    blockFloerGeometry_unaryMarkedData]
  have h₀ : (f ∘ (![a,b] : Fin 2 → O')) 0 = f a := rfl
  have h₁ : (f ∘ (![a,b] : Fin 2 → O')) 1 = f b := rfl
  rw [h₀,h₁]

/-- The actual global order of the sides of the unary disc is output then input. -/
theorem unary_sideLabels_eq (a b : O) :
    FloerGeometry.sideLabels (![a,b] : Fin 2 → O) = ![b,a] := by
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] in
/-- The original native unary chord tuple reads the actual output and input paths. -/
theorem unary_endPaths_eq (D : FloerGeometry (form := form) L) (a b : O)
    (input output : D.Generators a b) :
    D.endPaths ![a,b] (unaryInputs D a b input) output = UnaryStrip.unaryEndPaths input output := by
  funext i
  fin_cases i <;> rfl

end JainFirst.NativeInterface.V2
