module

public import JainFirst.NativeInterface.V2.FamilyAnalysis

/-!
# Native evaluation constraints in annular and marked families

Evaluation is an additional finite-dimensional equation, not a claim that every disc
is an evaluation submersion. The family parameter space includes the actual target-cycle
parameters. The combined derivative has index `fixed CR index + domain/cycle parameters
- number of evaluation equations * dim M`. The annular fixed CR normalization has no
rank term, because its Euler characteristic is zero. All maps and derivatives below are
of the very same native family. No arbitrary operator or expected-index label is accepted.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

variable {E H M O A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} [TopologicalSpace A]
  (P : A → SurfaceProblem (I := I) (M := M) (O := O))
  (classOf : ∀ a, SurfaceModuli (form := form) (L := L) (P a) → RelativeClass L)

/-- Combined CR/evaluation charts on the native incidence family, with actual index. -/
def IncidenceAnalyticAcceptance
    [TopologicalSpace (FamilyPoint (form := form) (L := L) P)]
    (branes : O → BraneData I M) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (δ : ℝ) (parameters equations : ℕ)
    (index : FamilyPoint (form := form) (L := L) P → ℤ) : Prop :=
  AdmissibleExponent p ∧ 0 < δ ∧ FamilyTopologyAcceptance P classOf ∧
    ∀ u : FamilyPoint (form := form) (L := L) P,
      ∃ (a₀ : A) (S : SobolevData) (planes : O → ℂ → Submodule ℝ E),
      ∃ (domain : OpenPartialHomeomorph (Fin parameters → ℝ) A)
        (ψ ψinv : (Fin parameters → ℝ) → ℂ → ℂ)
        (U core : Set (SurfaceW1p S (P a₀).surface (P a₀).interior (P a₀).side planes p ×
          (Fin parameters → ℝ)))
        (map : (SurfaceW1p S (P a₀).surface (P a₀).interior (P a₀).side planes p ×
          (Fin parameters → ℝ)) → ℂ → M)
        (frame : ∀ q w, TangentSpace I (map q w) ≃L[ℝ] E)
        (anchor : Fin equations → M)
        (f : (SurfaceW1p S (P a₀).surface (P a₀).interior (P a₀).side planes p ×
          (Fin parameters → ℝ)) →
          Lp E p (surfaceMeasure S (P a₀).interior) × (Fin equations → E)),
        SurfaceNormRealization (P a₀) S δ ∧ AdmissibleExponent p ∧
        FamilyCoefficientRealization P domain ψ a₀ ∧
        IsOpen U ∧ core ⊆ U ∧ U ⊆ closure core ∧ ContDiffOn ℝ ∞ f U ∧
        TubularChartRealization (I := I) (P a₀).surface (surfaceMeasure S (P a₀).interior) p
          (surfaceJet S (P a₀).surface) (ContinuousLinearMap.fst ℝ _ _)
          (SurfaceW1p S (P a₀).surface (P a₀).interior (P a₀).side planes p).subtypeL
          Prod.snd U core map ∧
        (∀ q ∈ U, q.2 ∈ domain.source ∧
          Set.BijOn (ψ q.2) (P a₀).surface (P (domain q.2)).surface ∧
          (∀ w ∈ (P a₀).surface, ψinv q.2 (ψ q.2 w) = w) ∧
          ContDiffOn ℝ ∞ (ψ q.2) (P a₀).surface ∧
          ContDiffOn ℝ ∞ (ψinv q.2) (P (domain q.2)).surface) ∧
        (∀ q ∈ core,
          let native := map q ∘ ψinv q.2
          ContMDiffOn 𝓘(ℝ, ℂ) I ∞ native (P (domain q.2)).surface ∧
          ((f q).1 : ℂ → E) =ᵐ[surfaceMeasure S (P a₀).interior]
            (fun w ↦ S.weight w • frame q w
              ((tangentSpaceCast I (native (ψ q.2 w)) (map q w))
                ((P (domain q.2)).residual (form := form) native (ψ q.2 w))))) ∧
        (∀ q ∈ U, ∃ labels : Fin equations ≃ Fin (P (domain q.2)).constraintCount,
          ∀ i, let Q := P (domain q.2)
            let value := map q (ψinv q.2 (Q.constraintPoint (labels i)))
            value ∈ (extChartAt I (anchor i)).source ∧
            Q.constraintValue (labels i) ∈ (extChartAt I (anchor i)).source ∧
            (f q).2 i = extChartAt I (anchor i) value -
              extChartAt I (anchor i) (Q.constraintValue (labels i))) ∧
        (∀ q ∈ core, ∀ a w, w ∈ (P a₀).side a → ∀ v,
          frame q w v ∈ planes a w ↔ (branes a).TangentAt (map q w) v) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ q ∈ U, ∀ w ∈ (P a₀).surface, ∀ v,
          ‖frame q w v‖ ≤ C * ‖tangentSpaceCastModel I (map q w) v‖ ∧
            ‖tangentSpaceCastModel I (map q w) v‖ ≤ C * ‖frame q w v‖) ∧
        (∀ a, ((P a₀).side a).Nonempty → ∃ (γ : ℝ → ℂ)
          (trace : SurfaceW1p S (P a₀).surface (P a₀).interior (P a₀).side planes p →L[ℝ]
            Lp E p (volume.restrict (Ioo (0 : ℝ) 1))),
          γ '' Ioo (0 : ℝ) 1 = (P a₀).side a ∧
          ∀ (ξ : ℂ → E)
            (v : SurfaceW1p S (P a₀).surface (P a₀).interior (P a₀).side planes p),
            ContDiffOn ℝ ∞ ξ (P a₀).surface →
            (v.val : ℂ → E × E × E) =ᵐ[surfaceMeasure S (P a₀).interior]
              surfaceJet S (P a₀).surface ξ →
            (trace v : ℝ → E) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun t ↦ ξ (γ t))) ∧
        (∀ q ∈ core, ∀ (ξ : ℂ → E)
          (v : SurfaceW1p S (P a₀).surface (P a₀).interior (P a₀).side planes p),
          ContDiffOn ℝ ∞ ξ (P a₀).surface →
          (v.val : ℂ → E × E × E) =ᵐ[surfaceMeasure S (P a₀).interior]
            surfaceJet S (P a₀).surface ξ →
          ∀ w ∈ (P a₀).surface, HasMFDerivAt 𝓘(ℝ) I
            (fun t : ℝ ↦ map (q + t • (v, 0)) w) 0
            ((1 : ℝ →L[ℝ] ℝ).smulRight ((frame q w).symm (ξ w)))) ∧
        ∃ e : OpenPartialHomeomorph {q // f q = 0} (FamilyPoint (form := form) (L := L) P),
          e.source = {q | q.val ∈ U} ∧ u ∈ e.target ∧
          ∀ q, ∀ _hq : q ∈ U, ∀ hf : f q = 0,
            ∃ v : (P (domain q.2)).Solutions (form := form) (L := L),
              EqOn v.val (map q ∘ ψinv q.2) (P (domain q.2)).surface ∧
              e ⟨q, hf⟩ = ⟨domain q.2, Quotient.mk _ v⟩ ∧
              HasFDerivAt f (fderiv ℝ f q) q ∧
              (fderiv ℝ f q).IsFredholm ∧ Surjective (fderiv ℝ f q) ∧
              index (e ⟨q, hf⟩) = (fderiv ℝ f q).index ∧
              ((fderiv ℝ (fun q ↦ (f q).1) q).comp
                (ContinuousLinearMap.inl ℝ _ _)).IsFredholm ∧
              (fderiv ℝ f q).index =
                ((fderiv ℝ (fun q ↦ (f q).1) q).comp
                  (ContinuousLinearMap.inl ℝ _ _)).index + parameters -
                    equations * Module.finrank ℝ E

end JainFirst.NativeInterface.V2
