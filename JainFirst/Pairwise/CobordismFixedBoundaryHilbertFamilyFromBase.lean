module

public import JainFirst.Pairwise.CobordismFixedBoundaryCompactHilbertFamily
public import JainFirst.Pairwise.CobordismFixedBoundaryCayleyBaseField

/-! Compactly supported Hilbert perturbations with no separately supplied
Cayley base field. The reference is the same strip datum's time-zero slice. -/

public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 180000

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  (σ : SmoothTwoForm I M) (hσ : σ.IsNondegenerate)
  (i : M → A) (normalize : A → M)

local notation "Λ" => HilbertParameters
local notation "Time" => ℝ × M
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I
local notation "End" => E →L[ℝ] E
local notation "EndAt" x:max => TangentSpace I x →L[ℝ] TangentSpace I x

/-- The noncompact Hilbert family starts at the given native StripData.
Its compatible reference and smooth valid Cayley base are derived, not
assumed. Only the free core and its admissible geometry are inputs. -/
theorem exists_nativeRelativeHilbertFamily_of_stripData_compactCore
    {U : Set A} (hU : IsOpen U) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (hiClosed : IsClosedEmbedding i)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (base : StripData (I := I) (M := M) σ)
    {K O : Set Time} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    let J := base.complexStructure.freezeSmooth 0
    ∃ C₀ : ∀ q : Time, EndAt q.2,
    (∀ q, (C₀ q).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2)) ∧
    (∀ q : Time, base.complexStructure.tangentEndomorphism q =
      compatibleCayleyFormula (show End from J.toEndomorphism q.2) (C₀ q)) ∧
    ∃ (D : Compacts (ℝ × A)) (χ : ℝ × A → ℝ) (S : Set Time) (r : ℝ)
      (family : Λ → StripData σ),
      ContDiff ℝ ∞ χ ∧ (∀ q ∈ K, χ (q.1, i q.2) = 1) ∧
      tsupport χ ⊆ interior (D : Set (ℝ × A)) ∧ IsCompact S ∧ S ⊆ O ∧
      0 < r ∧ (∀ a, (family a).hamiltonian = base.hamiltonian) ∧
      JointStripComplexSmooth (fun a ↦ (family a).complexStructure) ∧
      (∀ a (q : Time),
        (fun C : EndAt q.2 ↦
          C.toLinearMap ∈ (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2) ∧
          (family a).complexStructure.tangentEndomorphism q =
            compatibleCayleyFormula (show End from J.toEndomorphism q.2) C)
          (C₀ q + nativeRelativeHilbertCoefficient σ J i normalize D χ
            ((OpenPartialHomeomorph.univBall (0 : Λ) r) a) q)) ∧
      ∀ a q, (a = 0 ∨ q ∉ S) →
        (family a).complexStructure.tangentEndomorphism q = base.complexStructure.tangentEndomorphism q := by
  let J := base.complexStructure.freezeSmooth 0
  obtain ⟨hJ,C₀,hC₀,hSmooth₀,hBase⟩ := exists_nativeCayleyBaseField_of_stripData hσ base
  exact ⟨C₀,hC₀,hBase,exists_nativeRelativeHilbertFamily_of_compactCore
    σ hσ J i normalize hU hi hiClosed hN hdom hleft hJ base C₀ hC₀ hSmooth₀ hBase hK hO hKO⟩

end JainFirst.Native.Slice.Block.F3
