module

public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordDegree
public import JainFirst.Floer.V4.PairExistence.RoundGraphUntwistedBrane
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordDegree
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import all JainFirst.Floer.Strip

/-! The chosen actual graph chord determinant is nonzero by native transversality and depends only on the fixed height data. -/

public noncomputable section

open Function Manifold Matrix Module Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6300000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (X Y : Option V2.Label)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "H" => roundGraphHeightPairData G φ X Y
local notation "L" A:max => V2.decoratedLabels G A
local notation "B" A:max => graphBranes G φ (V2.decoration A)
local notation "σ" => sphereProductForm_isSymplectic D
local notation "C" A:max => HamiltonianChord (I := Iₛ) A (L X) (L Y)

/-- With the unchanged height Hamiltonian, the actual continuous chord has
the same endpoints and equation for the fixed reference pair. -/
@[expose] def roundGraphHeightChordOfSameHamiltonian (pair : StripData (I := Iₛ) (sphereProductForm D))
    (hH : pair.hamiltonian = (H).hamiltonian) (g : C pair) : C H :=
  ⟨g.val, by
    obtain ⟨h₀, h₁, hs, hv⟩ := g.property
    exact ⟨h₀, h₁, hs, fun t ht ↦ by simpa only [hH] using hv t ht⟩⟩

/-- The fixed geometric degree, assigned to the literal selected physical chord. -/
@[expose] def roundGraphRelativeChordGeometricDegree (pair : StripData (I := Iₛ) (sphereProductForm D))
    (hH : pair.hamiltonian = (H).hamiltonian) (g : C pair) : ZMod 2 :=
  roundGraphHeightChordGeometricDegree G φ X Y (roundGraphHeightChordOfSameHamiltonian G φ X Y pair hH g)

variable (g : HamiltonianChord (I := sphereProductModel (Dart E))
  (roundGraphHeightPairData G φ X Y) (V2.decoratedLabels G X) (V2.decoratedLabels G Y))

/-- The native reverse-flow upper parametrization reads the same point as the
actual lower parametrization of the chord. -/
theorem roundGraphHeightChordUpperParam_untwisted_image :
    roundGraphUntwistedBraneEmbedding G φ X Y true (roundGraphHeightChordUpperParam G φ X Y g) =
      g.val chordStart := by
  change chordFlow H 1 0 ((B Y).embedding (roundGraphHeightChordUpperParam G φ X Y g)) = _
  rw [← roundGraphHeightChordParam_flow G φ X Y g, chordFlow_trans H (σ).isNondegenerate,
    chordFlow_self, roundGraphHeightChordLowerParam_image]

/-- The exact reference chord determinant is nonzero for every actual chord. -/
theorem roundGraphHeightChordIntersectionDeterminant_ne_zero [Nonempty D] :
    roundGraphHeightChordIntersectionDeterminant G φ X Y g ≠ 0 := by
  let a : (B X).carrier := roundGraphHeightChordLowerParam G φ X Y g
  let b : (B Y).carrier := roundGraphHeightChordUpperParam G φ X Y g
  let U : (B Y).carrier → P := roundGraphUntwistedBraneEmbedding G φ X Y true
  let M₀ : (B X).modelSpace →L[ℝ] Fibre := mfderiv (B X).model Iₛ (B X).embedding a
  let M₁ : (B Y).modelSpace →L[ℝ] Fibre := mfderiv (B Y).model Iₛ U b
  let e₀ := graphBraneChordPositiveBasis G φ (V2.decoration X) a
  let e₁ := graphBraneChordPositiveBasis G φ (V2.decoration Y) b
  let B₀ := roundGraphHeightChordLowerFrame G φ X Y g
  let B₁ := roundGraphHeightChordUpperFrame G φ X Y g
  have hBase : U b = g.val chordStart := roundGraphHeightChordUpperParam_untwisted_image G φ X Y g
  have hU : (σ).isNondegenerate.IsLagrangianEmbedding (B Y).model U :=
    roundGraphUntwistedBraneEmbedding_lagrangian G φ X Y true
  let : IsManifold (B Y).model ∞ (B Y).carrier := (JainFirst.Floer.V4.graphBranes_valid G φ (V2.decoration Y)).1
  have hB₀ : B₀ = M₀.toLinearMap ∘ₗ e₀.equivFun.symm.toLinearMap := by
    ext z
    rfl
  have hB₁ : B₁ = M₁.toLinearMap ∘ₗ e₁.equivFun.symm.toLinearMap := by
    ext z
    rfl
  have hT₀ : B₀.range = M₀.range := by
    rw [hB₀, LinearMap.range_comp, LinearMap.range_eq_top.mpr e₀.equivFun.symm.surjective, Submodule.map_top]
  have hT₁ : B₁.range = M₁.range := by
    rw [hB₁, LinearMap.range_comp, LinearMap.range_eq_top.mpr e₁.equivFun.symm.surjective, Submodule.map_top]
  have hCompl : IsCompl M₀.range M₁.range := by
    exact chordFlowReverse_tangent_isCompl H σ (roundGraphHeightPairData_nativeNondegenerate G φ X Y)
      a b (roundGraphHeightChordParam_flow G φ X Y g)
  let Ω : SymplecticForm Fibre := (σ).isNondegenerate.symplecticFormAt (g.val chordStart)
  have hIso : Ω.IsIsotropic B₁.range := by
    rw [hT₁]
    apply SymplecticForm.isIsotropic_iff.mpr
    intro x hx y hy
    have hLag := SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.mp hU.isLagrangianMap b
    have h := SymplecticForm.isIsotropic_iff.mp hLag.isIsotropic x hx y hy
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply] at h
    let eval (p : P) (a b : Fibre) := (sphereProductForm D).eval₂ p a b
    have hEval : Ω x y = eval (g.val chordStart) x y :=
      (σ).isNondegenerate.symplecticFormAt_apply (g.val chordStart) x y
    exact hEval.trans ((congrArg (fun p ↦ eval p x y) hBase).symm.trans h)
  have hBi : Injective B₁ := by
    rw [hB₁]
    exact (hU.isImmersion.mfderiv_injective (by simp) b).comp e₁.equivFun.symm.injective
  change (symplecticBoundaryPairingMatrix Ω B₀ B₁).det ≠ 0
  apply det_symplecticBoundaryPairingMatrix_ne_zero Ω B₀ B₁ hBi hIso
  simpa only [hT₀, hT₁] using hCompl

end JainFirst.Floer.V4

