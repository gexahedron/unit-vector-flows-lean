module

public import JainFirst.NativeInterface.V2.BlockPolygonCollarWindow
public import JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters

/-! A solution of the selected parameter family solves the unchanged base
equation on all its actual open harmonic collars. -/

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable {A E H M O : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} {n : ℕ}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M)
  (hJ : form.Compatible J)
  (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
  (X : Fin (n+1) → O) (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (u : ℂ → M)
  (η : ℕ → A → ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ r v, ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
    (fun p : A × ℂ × M ↦ η r p.1 p.2.1 p.2.2 v))

local notation "Base" => blockFloerGeometry (L := L) P J hJ degree

include hn in
theorem harmonicBlockCollarSolution_of_parameter (a : A)
    (hZero : PerturbedCR ((blockSeedParameterGeometry η hη (Base) a).polygonData n X d₀.val) u) :
    HarmonicBlockCollarSolution P J hJ degree X d₀ u := by
  apply harmonicBlockCollarSolution_of_perturbation_agreement P J hJ degree X d₀ u _ hZero
  · intro i q hq x
    dsimp only
    let z := (((Base).polygonData n X d₀.val).endChart i).toFun q
    have hq' := interior_subset hq
    have hSeed (r : ℕ) : blockSeedHamiltonian r (η r a) d₀.val z x = 0 := by
      unfold z
      rw [blockFloerGeometry_chart d₀.val hn P X J hJ degree i hq'.2]
      exact blockSeedHamiltonian_zero_on_harmonicChart d₀.val hn r (η r a) i hq' x
    change ((blockSeedParameterGeometry η hη (Base) a).polygonData n X d₀.val).hamiltonianForm z x =
      ((Base).polygonData n X d₀.val).hamiltonianForm z x
    rw [blockSeedParameterGeometry,blockSeedFamilyFloerGeometry_form]
    simp only [blockSeedFamilyHamiltonian,hSeed,Finset.sum_const_zero,add_zero]
  · intro i q _
    rw [blockSeedParameterGeometry,blockSeedFamilyFloerGeometry_structure]

end JainFirst.NativeInterface.V2
