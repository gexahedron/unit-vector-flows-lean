module

public import JainFirst.Unconditional.CrossBlock.Energy.FactorMaslovArea
public import JainFirst.Native.BlockC2RelativeNaturality
import all JainFirst.Native.BlockC2RelativeNaturality
import all TauCeti.Topology.Category.TopPair
import all JainFirst.Unconditional.CrossBlock.Energy.FactorMaslovArea
import all JainFirst.Unconditional.Extraction.EnergyArea.LabelCharts

/-!
# Actual relative integration under a prescribed factor coordinate change

Both supports retain the same parameter carrier. The induced pair
isomorphism and support diffeomorphism are constructed from the prescribed
ambient diffeomorphism, and integration naturality is proved on every full
integral relative class.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalFactor

open JainFirst.Unconditional.CrossBlock
open JainFirst.Unconditional.Extraction.EnergyArea JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E₀ H₀ E₁ H₁ B Hβ : Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace H₀] [TopologicalSpace H₁] [TopologicalSpace Hβ]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {I₁ : ModelWithCorners ℝ E₁ H₁}
  {Iβ : ModelWithCorners ℝ B Hβ}
  {M₀ M₁ N : Type}
  [MetricSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [SecondCountableTopology M₀] [SigmaCompactSpace M₀]
  [MetricSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [SecondCountableTopology M₁] [SigmaCompactSpace M₁]
  [TopologicalSpace N] [ChartedSpace Hβ N] [IsManifold Iβ ∞ N]

/-- The prescribed diffeomorphism identifies precisely the two actual
embedded supports, without selecting a new parametrization. -/
def factorPairIso (f : M₀ ≃ₘ⟮I₀, I₁⟯ M₁)
    (β₀ : SmoothEmbedding Iβ I₀ ∞ N M₀) (β₁ : SmoothEmbedding Iβ I₁ ∞ N M₁)
    (hβ : ∀ x, f (β₀ x) = β₁ x) :
    TopPair.ofSubset (X := TopCat.of M₀) (range β₀) ≅
      TopPair.ofSubset (X := TopCat.of M₁) (range β₁) :=
  TopPair.ofSubsetIso f.toHomeomorph (by
    intro p
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, (hβ x).symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, f.injective ((hβ x).trans hx)⟩)

/-- Relative integration along the actual coordinate pair isomorphism.
The form equality is a geometric pullback, not a supplied area identity. -/
theorem factorArea_transport (f : M₀ ≃ₘ⟮I₀, I₁⟯ M₁)
    (β₀ : SmoothEmbedding Iβ I₀ ∞ N M₀) (β₁ : SmoothEmbedding Iβ I₁ ∞ N M₁)
    (hβ : ∀ x, f (β₀ x) = β₁ x)
    (form₀ : SmoothTwoForm I₀ M₀) (hform₀ : mextDeriv form₀.val = 0)
    (hvan₀ : mpullback Iβ I₀ β₀ form₀.val = 0)
    (form₁ : SmoothTwoForm I₁ M₁) (hform₁ : mextDeriv form₁.val = 0)
    (hvan₁ : mpullback Iβ I₁ β₁ form₁.val = 0)
    (hf : mpullback I₀ I₁ f form₁.val = form₀.val)
    (b : ↥((TopPair.ofSubset (X := TopCat.of M₀) (range β₀)).singularHomology Zₘ 2)) :
    factorArea form₁ hform₁ β₁ hvan₁
      (TopPair.singularHomologyMap (factorPairIso f β₀ β₁ hβ).hom Zₘ 2 b) =
        factorArea form₀ hform₀ β₀ hvan₀ b := by
  let :=  factorCharts β₀
  let :=  factor_isManifold β₀
  let :=  factor_sigmaCompact β₀
  let :=  factorCharts β₁
  let :=  factor_isManifold β₁
  let :=  factor_sigmaCompact β₁
  have : IsManifold (factorBrane β₀).model ∞ (factorBrane β₀).carrier :=
    inferInstanceAs (IsManifold Iβ ∞ N)
  have : IsManifold (factorBrane β₁).model ∞ (factorBrane β₁).carrier :=
    inferInstanceAs (IsManifold Iβ ∞ N)
  let a₀ : range β₀ ≃ₘ⟮Iβ, Iβ⟯ N := supportDiffeomorph (factorBrane β₀) rfl β₀.isSmoothEmbedding.isEmbedding
  let a₁ : range β₁ ≃ₘ⟮Iβ, Iβ⟯ N := supportDiffeomorph (factorBrane β₁) rfl β₁.isSmoothEmbedding.isEmbedding
  let k : range β₀ ≃ₘ⟮Iβ, Iβ⟯ range β₁ := a₀.trans a₁.symm
  have hv₀ (p : range β₀) : β₀ (a₀ p) = p.val :=
    congrFun (supportDiffeomorph_val (factorBrane β₀) rfl β₀.isSmoothEmbedding.isEmbedding) p
  have hv₁ (p : range β₁) : β₁ (a₁ p) = p.val :=
    congrFun (supportDiffeomorph_val (factorBrane β₁) rfl β₁.isSmoothEmbedding.isEmbedding) p
  have hk (p : range β₀) : (k p).val = f p.val := by
    calc
      (k p).val = β₁ (a₁ (k p)) := (hv₁ _).symm
      _ = β₁ (a₀ p) := by rw [show a₁ (k p) = a₀ p from a₁.apply_symm_apply _]
      _ = f (β₀ (a₀ p)) := (hβ _).symm
      _ = f p.val := congrArg f (hv₀ p)
  have hcomm : f ∘ (Subtype.val : range β₀ → M₀) =
      (Subtype.val : range β₁ → M₁) ∘ k := funext fun p ↦ (hk p).symm
  have ha := relativeArea_naturality
    (factor_contMDiff_val β₀) Topology.IsEmbedding.subtypeVal
    (factor_contMDiff_val β₁) Topology.IsEmbedding.subtypeVal
    f.contMDiff k.contMDiff hcomm form₀ hform₀
    (factor_pullback_zero β₀ form₀ hvan₀) form₁ hform₁
    (factor_pullback_zero β₁ form₁ hvan₁) hf
  have hp : continuousRelativePairMap
      (factor_contMDiff_val β₀) Topology.IsEmbedding.subtypeVal
      (factor_contMDiff_val β₁) Topology.IsEmbedding.subtypeVal
      f.contMDiff k.contMDiff hcomm = (factorPairIso f β₀ β₁ hβ).hom := by
    apply TopPair.hom_ext_of_fst
    exact TopCat.ext fun _ ↦ rfl
  rw [hp] at ha
  exact ConcreteCategory.congr_hom ha b

end JainFirst.Pairwise.NativeCylindricalFactor
