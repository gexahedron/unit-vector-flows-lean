module

public import JainFirst.NativeInterface.V2.SurfaceBuildings

/-!
# Realization of marked and annular parameter families

A family point remembers its actual domain parameter and actual map. Fixed-domain
regularity is insufficient for the unit and annulus families. The source below is the
literal completed map space plus a genuine local coordinate chart on the actual
parameter domain. The section is the pulled-back geometric residual on a dense smooth
core, its map derivative is the actual first variation, and its zeros cover the native
family quotient through local homeomorphisms. Index labels must equal these derivatives.

An arbitrary topology is rejected by the sequential identity in `FamilyTopologyAcceptance`.
Zero-dimensional substitute spaces are not accepted as arguments. Empty atlases are
legitimate precisely when the native family has no points; a blanket rejection would
be false. No analytic existence theorem is asserted by defining these Props.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

variable {E H M O A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} [TopologicalSpace A]
  (P : A → SurfaceProblem (I := I) (M := M) (O := O))
  (classOf : ∀ a, SurfaceModuli (form := form) (L := L) (P a) → RelativeClass L)

/-- The native parameter and map carrier, with no selected counted subset. -/
abbrev FamilyPoint := Σ a, SurfaceModuli (form := form) (L := L) (P a)

/-- Unbroken family convergence uses actual smooth domain identifications tending to
the identity, all map derivatives, the actual energy and the integral class. -/
def FamilyConverges (u : ℕ → FamilyPoint (form := form) (L := L) P)
    (v : FamilyPoint (form := form) (L := L) P) : Prop :=
  Tendsto (fun m ↦ (u m).1) atTop (𝓝 v.1) ∧
    ∃ ψ ψinv : ℕ → ℂ → ℂ,
      (∀ m, Set.BijOn (ψ m) (P v.1).surface (P (u m).1).surface ∧
        (∀ w ∈ (P v.1).surface, ψinv m (ψ m w) = w) ∧
        (∀ w ∈ (P (u m).1).surface, ψ m (ψinv m w) = w) ∧
        ContDiffOn ℝ ∞ (ψ m) (P v.1).surface ∧
        ContDiffOn ℝ ∞ (ψinv m) (P (u m).1).surface) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ (P v.1).surface → ∀ k,
        TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ k (ψ m) (P v.1).surface)
          (iteratedFDerivWithin ℝ k id (P v.1).surface) atTop K) ∧
      (∀ y : M, ∀ K : Set ℂ, IsCompact K →
        K ⊆ (P v.1).surface ∩ v.2.out.val ⁻¹' (extChartAt I y).source → ∀ k,
        TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ k
          (extChartAt I y ∘ (u m).2.out.val ∘ ψ m) (P v.1).surface)
          (iteratedFDerivWithin ℝ k (extChartAt I y ∘ v.2.out.val) (P v.1).surface)
          atTop K) ∧
      Tendsto (fun m ↦ surfaceEnergy P (u m).1 (u m).2.out) atTop
        (𝓝 (surfaceEnergy P v.1 v.2.out)) ∧
      (∀ᶠ m in atTop, classOf (u m).1 (u m).2 = classOf v.1 v.2)

/-- The family topology is pinned to actual convergence, with enough countability to
make this a topological identification rather than an arbitrary sequential shadow. -/
def FamilyTopologyAcceptance [TopologicalSpace (FamilyPoint (form := form) (L := L) P)] :
    Prop :=
  T2Space (FamilyPoint (form := form) (L := L) P) ∧
    FirstCountableTopology (FamilyPoint (form := form) (L := L) P) ∧
    ∀ u v, Tendsto u atTop (𝓝 v) ↔ FamilyConverges P classOf u v

/-- Joint smoothness of the actual coefficient family in its genuine domain chart.
Source transport preserves the actual labelled arcs, and no unrelated parameter family
is substituted for the native modulus or marked-domain parameter. -/
def FamilyCoefficientRealization {parameters : ℕ}
    (domain : OpenPartialHomeomorph (Fin parameters → ℝ) A)
    (ψ : (Fin parameters → ℝ) → ℂ → ℂ) (a₀ : A) : Prop :=
  ContDiffOn ℝ ∞ (fun q : (Fin parameters → ℝ) × ℂ ↦ ψ q.1 q.2)
    (domain.source ×ˢ (P a₀).surface) ∧
    (∀ t ∈ domain.source, ∀ a, MapsTo (ψ t) ((P a₀).side a) ((P (domain t)).side a)) ∧
    (∀ t ∈ domain.source,
      ∃ e : Fin (P a₀).endCount ≃ Fin (P (domain t)).endCount,
      ∃ R : ℝ, 0 ≤ R ∧ ∀ i,
        (P a₀).outgoing i = (P (domain t)).outgoing (e i) ∧
        (P a₀).ends i = (P (domain t)).ends (e i) ∧
        ∀ s (v : Floer.ChordInterval),
          (if (P a₀).outgoing i then s ≤ -R else R ≤ s) →
          ψ t ((P a₀).endChart i (s, v)) = (P (domain t)).endChart (e i) (s, v)) ∧
    ContMDiffOn ((𝓘(ℝ, Fin parameters → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun q ↦ (P (domain q.1)).hamiltonianReal (ψ q.1 q.2.1) q.2.2)
      (domain.source ×ˢ (P a₀).surface ×ˢ univ) ∧
    ContMDiffOn ((𝓘(ℝ, Fin parameters → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun q ↦ (P (domain q.1)).hamiltonianImag (ψ q.1 q.2.1) q.2.2)
      (domain.source ×ˢ (P a₀).surface ×ˢ univ) ∧
    ∀ x : M, ContDiffOn ℝ ∞
      (fun q : (Fin parameters → ℝ) × ℂ × E ↦ inTangentCoordinates I I id id
        (((P (domain q.1)).complexStructure (ψ q.1 q.2.1)).toEndomorphism)
          x ((extChartAt I x).symm q.2.2))
      (domain.source ×ˢ (P a₀).surface ×ˢ (extChartAt I x).target)

/-- Every family point has a realized completed map/domain chart and its true index.
The finite domain directions are supplied by a local homeomorphism to the actual A.
No chart for a multiply-covered detached bubble is included in this regularity scope. -/
def FamilyAnalyticAcceptance
    [TopologicalSpace (FamilyPoint (form := form) (L := L) P)]
    (branes : O → BraneData I M) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (δ : ℝ) (parameters : ℕ)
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
        (f : (SurfaceW1p S (P a₀).surface (P a₀).interior (P a₀).side planes p ×
          (Fin parameters → ℝ)) → Lp E p (surfaceMeasure S (P a₀).interior)),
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
          (f q : ℂ → E) =ᵐ[surfaceMeasure S (P a₀).interior]
            (fun w ↦ S.weight w • frame q w
              ((tangentSpaceCast I (native (ψ q.2 w)) (map q w))
                ((P (domain q.2)).residual (form := form) native (ψ q.2 w))))) ∧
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
              (fderiv ℝ f q).index =
                ((fderiv ℝ f q).comp (ContinuousLinearMap.inl ℝ _ _)).index + parameters

/-- A topology whose convergence differs from the native family convergence is rejected. -/
theorem not_familyTopologyAcceptance_of_disagreement
    [TopologicalSpace (FamilyPoint (form := form) (L := L) P)]
    (u : ℕ → FamilyPoint (form := form) (L := L) P)
    (v : FamilyPoint (form := form) (L := L) P)
    (h : ¬ (Tendsto u atTop (𝓝 v) ↔ FamilyConverges P classOf u v)) :
    ¬ FamilyTopologyAcceptance P classOf := fun hr ↦ h (hr.2.2 u v)

end JainFirst.NativeInterface.V2
