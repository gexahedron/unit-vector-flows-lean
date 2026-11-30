module

public import JainFirst.NativeInterface.V2.BlockPolygonCollarWindow

/-! One finite-norm weighted window retains the genuine transported
reference residual and every seed supported in the original compact core. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} {n : ℕ}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M)
  (hJ : form.Compatible J) (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
  (X : Fin (n+1) → O) (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)

local notation "A" => harmonicNormalizedSource hn d₀
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "ν" => polygonSurfaceMeasure (Sₐ) d₀.val

theorem exists_harmonicBlockAffineWeightedWindow
    (u : ℂ → M) (hu : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ u d₀.val.surface)
    (hCollar : HarmonicBlockCollarSolution P J hJ degree X d₀ u)
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ d₀.val.surface)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ (range d₀.val.puncture)ᶜ ∧
      EqOn χ 1 K ∧ ∃ window : Lp ℝ p (ν),
        (window =ᵐ[(ν)] fun w ↦ (Sₐ).weight w.val * χ w.val) ∧
        ∀ a ∈ (A).transportParameters, ∀ w ∈ Floer.openDisc,
          χ w • harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u a w =
            harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u a w := by
  obtain ⟨J₀,hJ₀,hJ₀D,hOff⟩ :=
    harmonicBlockReferenceResidual_compact_support_of_collarSolution P J hJ degree X hn d₀ δ u hu hCollar
  obtain ⟨χ,hχ,_,hOne,hχc,hχs,hMem⟩ :=
    exists_polygonWeightedWindow (harmonicPolygonSobolevData_valid d₀.val hn δ)
      (hK.union hJ₀) (union_subset hKD hJ₀D) p
  let x := hMem.toLp (fun z ↦ (Sₐ).weight z * χ z)
  refine ⟨χ,hχ,hχc,hχs,fun z hz ↦ interior_subset (hOne (Or.inl hz)),
    polygonSurfaceLpEquiv (Sₐ) d₀.val p x,?_,?_⟩
  · refine (polygonSurfaceLpEquiv_ae (Sₐ) d₀.val p x).trans ?_
    have hx : (x : ℂ → ℝ) =ᵐ[(Sₐ).measure.restrict d₀.val.surface] fun z ↦ (Sₐ).weight z * χ z := by
      rw [measure_restrict_polygonSurface]
      exact MemLp.coeFn_toLp hMem
    exact (ae_restrict_iff_subtype (measurableSet_polygonSurface d₀.val)).1 hx
  · intro a ha w hw
    by_cases hwJ : w ∈ J₀
    · have hEq : χ w = 1 := interior_subset (hOne (Or.inr hwJ))
      rw [hEq,one_smul]
    · rw [hOff a ha w hw hwJ,smul_zero]

end JainFirst.NativeInterface.V2
