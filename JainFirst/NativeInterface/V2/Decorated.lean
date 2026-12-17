module

public import JainFirst.NativeInterface.V2.Analysis
public import JainFirst.NativeInterface.V2.Boundary

/-!
# Stabilized marked domains and the actual annulus modulus

These are new domains, with no V1 replacement: ordinary `Domain n` does not encode
units or annuli. The marked parameter count is `n-2+b+2i`; the annulus has Euler
characteristic zero. The two-node boundary degeneration is a graph with two vertices
and two edges, not a rooted disc tree. All analytic assertions below are open Props.

A zero-dimensional chart is rejected by the fixed completion unless that completion
really is trivial. Empty solution atlases are legitimate only for empty native moduli;
empty boundary lists fail coverage when an actual degeneration exists. These facts
are inherited from `CompletionRealization` and `BoundaryExhaustionAcceptance`.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function MeasureTheory Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

/-- A disc with additional unconstrained marks; forgetting them retains the base domain. -/
structure MarkedDomain (n b i : ℕ) where
  /-- Native punctured disc. -/
  base : Domain n
  /-- Free boundary marks, not extra chord punctures. -/
  boundaryMark : Fin b → ℂ
  /-- Free interior marks. -/
  interiorMark : Fin i → ℂ

/-- Actual mark locations, distinctness and stabilization. -/
def MarkedDomain.Valid {n b i : ℕ} (d : MarkedDomain n b i) : Prop :=
  (∀ j, d.boundaryMark j ∈ d.base.surface ∩ Floer.discBoundary) ∧
    (∀ j, d.interiorMark j ∈ Floer.openDisc) ∧
    Injective d.boundaryMark ∧ Injective d.interiorMark ∧ 3 ≤ n + 1 + b + 2 * i

/-- Real dimension after removing the three disc automorphisms. -/
def markedDimension (n b i : ℕ) : ℤ := (n : ℤ) - 2 + b + 2 * i

/-- Literal annulus in Ritter--Smith (11.2), including both distinguished punctures. -/
def annulusSurface (r : ℝ) : Set ℂ :=
  {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ r ∧ w ≠ -1 ∧ w ≠ (r : ℂ)}

/-- The open annulus where the CR equation is tested. -/
def annulusInterior (r : ℝ) : Set ℂ := {w | 1 < ‖w‖ ∧ ‖w‖ < r}

/-- The actual two modulus limits and the coupled two-node boundary smoothing. -/
def AnnulusModulusRealization (r : ℝ → ℝ) (leftNeck rightNeck : ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioo (0 : ℝ) 1, 1 < r t) ∧
    ContDiffOn ℝ ∞ r (Ioo 0 1) ∧
    Tendsto r (𝓝[>] 0) (𝓝 1) ∧ Tendsto r (𝓝[<] 1) atTop ∧
    Tendsto leftNeck (𝓝[>] 0) atTop ∧ Tendsto rightNeck (𝓝[>] 0) atTop ∧
    ∃ C : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, |leftNeck t - rightNeck t| ≤ C

/-- An ordinary polygon has Euler characteristic one, an annulus zero. -/
inductive SurfaceKind
  | markedDisc
  | annulus
  deriving DecidableEq

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Smooth coefficients and actual source sets of a decorated analytic problem. -/
structure SurfaceProblem where
  /-- Which of the two native surface types is used. -/
  kind : SurfaceKind
  /-- The closed punctured source. -/
  surface : Set ℂ
  /-- Interior source. -/
  interior : Set ℂ
  /-- Labelled boundary arcs. -/
  side : O → Set ℂ
  /-- All chord ends of this particular surface. -/
  endCount : ℕ
  /-- Free boundary marks, retained under forgetting and stabilization. -/
  boundaryMarks : List ℂ
  /-- Free interior marks. -/
  interiorMarks : List ℂ
  /-- Additional outer-boundary chord punctures in the annular family. -/
  otherPunctures : List ℂ
  /-- Brane preceding each chord end. -/
  lowerLabel : Fin endCount → O
  /-- Brane following each chord end. -/
  upperLabel : Fin endCount → O
  /-- Number of actual evaluation constraints. Their target parameters belong to the family. -/
  constraintCount : ℕ
  /-- Source marked points at which evaluation is constrained. -/
  constraintPoint : Fin constraintCount → ℂ
  /-- Actual incidence values, obtained from the chosen cycle or correspondence. -/
  constraintValue : Fin constraintCount → M
  /-- Actual Hamiltonian one-form, real coefficient. -/
  hamiltonianReal : ℂ → M → ℝ
  /-- Actual Hamiltonian one-form, imaginary coefficient. -/
  hamiltonianImag : ℂ → M → ℝ
  /-- Actual compatible almost complex structure. -/
  complexStructure : ℂ → SmoothAlmostComplexStructure I M
  /-- The actual punctures, in the same order as the chord ends. -/
  puncture : Fin endCount → ℂ
  /-- End charts in actual source coordinates. -/
  endChart : Fin endCount → ℝ × ℝ → ℂ
  /-- The outgoing sign at each end. -/
  outgoing : Fin endCount → Bool
  /-- Specified native chord paths. -/
  ends : Fin endCount → C(Floer.ChordInterval, M)

/-- Actual derivative `du-X_K` on a decorated surface. -/
def SurfaceProblem.derivative (P : SurfaceProblem (I := I) (M := M) (O := O))
    (u : ℂ → M) (w v : ℂ) : TangentSpace I (u w) :=
  mfderivWithin 𝓘(ℝ, ℂ) I u P.surface w v -
    v.re • form.hamiltonianVectorField (P.hamiltonianReal w) (u w) -
    v.im • form.hamiltonianVectorField (P.hamiltonianImag w) (u w)

/-- Literal geometric CR residual, in the same sign convention as polygons. -/
def SurfaceProblem.residual (P : SurfaceProblem (I := I) (M := M) (O := O))
    (u : ℂ → M) (w : ℂ) : TangentSpace I (u w) :=
  P.derivative (form := form) u w Complex.I -
    P.complexStructure w (u w) (P.derivative (form := form) u w 1)

/-- Native smooth finite-energy solutions on this actual decorated domain. -/
def SurfaceProblem.Solutions (P : SurfaceProblem (I := I) (M := M) (O := O)) :
    Set (ℂ → M) :=
  {u | ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u P.surface ∧
    (∀ a, MapsTo u (P.side a) (L a)) ∧
    (∀ w ∈ P.interior, P.residual (form := form) u w = 0) ∧
    (∀ i, u (P.constraintPoint i) = P.constraintValue i) ∧
    IntegrableOn (fun w ↦ form.eval₂ (u w) (P.derivative (form := form) u w 1)
      (P.derivative (form := form) u w Complex.I)) P.interior ∧
    ∀ j, TendstoUniformlyOn
      (fun s (t : Floer.ChordInterval) ↦ u (P.endChart j (s, t))) (P.ends j)
      (Floer.endFilter (P.outgoing j)) univ}

/-- A decorated source is exactly the stated marked disc or annulus, not a free set. -/
def DomainRealization (P : SurfaceProblem (I := I) (M := M) (O := O))
    {n b i : ℕ} (d : MarkedDomain n b i) (r : ℝ) : Prop :=
  (match P.kind with
    | .markedDisc => d.Valid ∧ P.surface = d.base.surface ∧ P.interior = Floer.openDisc ∧
        P.boundaryMarks = List.ofFn d.boundaryMark ∧
        P.interiorMarks = List.ofFn d.interiorMark ∧ P.otherPunctures = [] ∧
        P.endCount = n + 1 ∧ List.ofFn P.puncture = List.ofFn d.base.puncture
    | .annulus => 1 < r ∧ P.surface = annulusSurface r \ {w | w ∈ P.otherPunctures} ∧
        P.interior = annulusInterior r ∧ P.otherPunctures.Nodup ∧
        (∀ w ∈ P.otherPunctures, ‖w‖ = r ∧ w ≠ (r : ℂ)) ∧
        P.endCount = 2 + P.otherPunctures.length ∧
        List.ofFn P.puncture = [-1, (r : ℂ)] ++ P.otherPunctures) ∧
    (⋃ a, P.side a) = P.surface \ P.interior ∧
    (∀ a b, a ≠ b → Disjoint (P.side a) (P.side b)) ∧
    (∀ a, IsClopen {w : ↥(P.surface \ P.interior) | w.val ∈ P.side a}) ∧
    P.boundaryMarks.Nodup ∧ P.interiorMarks.Nodup ∧
    (∀ a, P.side a ⊆ P.surface \ P.interior) ∧
    ContMDiffOn ((𝓘(ℝ, ℂ)).prod I) 𝓘(ℝ) ∞
      (fun q : ℂ × M ↦ P.hamiltonianReal q.1 q.2) (P.surface ×ˢ univ) ∧
    ContMDiffOn ((𝓘(ℝ, ℂ)).prod I) 𝓘(ℝ) ∞
      (fun q : ℂ × M ↦ P.hamiltonianImag q.1 q.2) (P.surface ×ˢ univ) ∧
    (∀ w ∈ P.surface, form.Compatible (P.complexStructure w)) ∧
    ∀ w ∈ P.surface \ P.interior, ∀ x,
      (Complex.I * w).re * P.hamiltonianReal w x +
        (Complex.I * w).im * P.hamiltonianImag w x = 0

/-- Raw jets in the actual decorated source frame. -/
def surfaceJet (S : SobolevData) (surface : Set ℂ) (ξ : ℂ → E) (w : ℂ) : E × E × E :=
  S.weight w • (ξ w, fderivWithin ℝ ξ surface w (S.first w),
    fderivWithin ℝ ξ surface w (S.second w))

/-- Actual cylindrical measure on this source, including annuli outside the unit disc. -/
def surfaceMeasure (S : SobolevData) (interior : Set ℂ) : Measure ℂ :=
  (volume.withDensity S.density).restrict interior

/-- Smooth positive source frame and literal cylindrical end normalization. -/
def SurfaceNormRealization
    (P : SurfaceProblem (I := I) (M := M) (O := O)) (S : SobolevData) (δ : ℝ) : Prop :=
  0 < δ ∧ ContDiffOn ℝ ∞ S.first P.surface ∧ ContDiffOn ℝ ∞ S.second P.surface ∧
    ContDiffOn ℝ ∞ S.weight P.surface ∧ Measurable S.density ∧
    (∀ w ∈ P.surface, 0 < S.weight w ∧ 0 < S.density w ∧ S.density w < (∞ : ℝ≥0∞) ∧
      Bijective (fun v : ℝ × ℝ ↦ v.1 • S.first w + v.2 • S.second w)) ∧
    ∀ j w, w ∈ interior (Floer.endHalfStrip (P.outgoing j)) →
      S.first (P.endChart j w) = fderiv ℝ (P.endChart j) w (1, 0) ∧
      S.second (P.endChart j w) = fderiv ℝ (P.endChart j) w (0, 1) ∧
      S.density (P.endChart j w) *
        ENNReal.ofReal (‖fderiv ℝ (P.endChart j) w (1, 0)‖ ^ 2) = 1 ∧
      S.weight (P.endChart j w) = Real.exp (δ * |w.1|)

/-- The literal decorated-surface weighted jet completion. -/
def SurfaceW1p (S : SobolevData) (surface interior : Set ℂ) (side : O → Set ℂ)
    (planes : O → ℂ → Submodule ℝ E) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Lp (E × E × E) p (surfaceMeasure S interior)) :=
  (Submodule.span ℝ {v : Lp (E × E × E) p (surfaceMeasure S interior) |
    ∃ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ surface ∧
    HasCompactSupport ξ ∧ (∀ a w, w ∈ side a → ξ w ∈ planes a w) ∧
    (v : ℂ → E × E × E) =ᵐ[surfaceMeasure S interior] surfaceJet S surface ξ}).topologicalClosure

/-- Realization of a decorated section and derivative in its actual completed spaces.
The model includes precisely the prescribed domain and incidence parameters. -/
def SurfaceSectionRealization
    (P : SurfaceProblem (I := I) (M := M) (O := O)) (S : SobolevData)
    (planes : O → ℂ → Submodule ℝ E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (parameters : ℕ)
    (U core : Set (SurfaceW1p S P.surface P.interior P.side planes p × (Fin parameters → ℝ)))
    (map : (SurfaceW1p S P.surface P.interior P.side planes p × (Fin parameters → ℝ)) → ℂ → M)
    (frame : ∀ q w, TangentSpace I (map q w) ≃L[ℝ] E)
    (f : (SurfaceW1p S P.surface P.interior P.side planes p × (Fin parameters → ℝ)) →
      Lp E p (surfaceMeasure S P.interior)) : Prop :=
  AdmissibleExponent p ∧ IsOpen U ∧ core ⊆ U ∧ U ⊆ closure core ∧
    ContDiffOn ℝ ∞ f U ∧
    TubularChartRealization (I := I) P.surface (surfaceMeasure S P.interior) p
      (surfaceJet S P.surface) (ContinuousLinearMap.fst ℝ _ _)
      (SurfaceW1p S P.surface P.interior P.side planes p).subtypeL Prod.snd U core map ∧
    (∀ q ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (map q) P.surface ∧
      (f q : ℂ → E) =ᵐ[surfaceMeasure S P.interior]
        (fun w ↦ S.weight w • frame q w (P.residual (form := form) (map q) w))) ∧
    (∀ q ∈ U, f q = 0 ↔ map q ∈ P.Solutions (form := form) (L := L)) ∧
    (∀ q ∈ core, ∀ (ξ : ℂ → E) (v : SurfaceW1p S P.surface P.interior P.side planes p),
      ContDiffOn ℝ ∞ ξ P.surface →
      (v.val : ℂ → E × E × E) =ᵐ[surfaceMeasure S P.interior] surfaceJet S P.surface ξ →
      ∀ w ∈ P.surface, HasMFDerivAt 𝓘(ℝ) I
        (fun t : ℝ ↦ map (q + t • (v, 0)) w) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((frame q w).symm (ξ w)))) ∧
    ∀ q ∈ U, f q = 0 → HasFDerivAt f (fderiv ℝ f q) q ∧
      (fderiv ℝ f q).IsFredholm ∧ Surjective (fderiv ℝ f q)

/-- The fixed-domain annular index uses Euler characteristic zero. The domain-family
and evaluation-constraint dimensions are displayed separately, with their actual values. -/
def AnnularIndexRealization {W F B : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (fixed : W →L[ℝ] F) (total : B →L[ℝ] F) (maslov caps : ℤ)
    (domainParameters incidenceCodimension : ℕ) : Prop :=
  fixed.IsFredholm ∧ total.IsFredholm ∧ fixed.index = maslov - caps ∧
    total.index = fixed.index + domainParameters - incidenceCodimension

/-- A stabilized marked family has exactly its marked-domain dimension, including
forgetful directions; ordinary unmarked indices do not suffice for units. -/
def MarkedIndexRealization {W F B : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (fixed : W →L[ℝ] F) (total : B →L[ℝ] F) (n b i family : ℕ) : Prop :=
  fixed.IsFredholm ∧ total.IsFredholm ∧
    total.index = fixed.index + markedDimension n b i + family

/-- Both annular boundary nodes belong to one modulus. A single-node substitute fails. -/
def CoupledAnnularBoundary (vertices nodes : ℕ) (smoothing₁ smoothing₂ : ℝ → ℝ) : Prop :=
  vertices = 2 ∧ nodes = 2 ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, 0 < smoothing₁ t ∧ 0 < smoothing₂ t) ∧
    Tendsto smoothing₁ (𝓝[>] 0) (𝓝 0) ∧ Tendsto smoothing₂ (𝓝[>] 0) (𝓝 0)

/-- A one-node boundary degeneration cannot discharge the annular domain contract. -/
theorem not_coupledAnnularBoundary_one_node (v : ℕ) (a b : ℝ → ℝ) :
    ¬ CoupledAnnularBoundary v 1 a b := by
  intro h
  have hn : (1 : ℕ) = 2 := h.2.1
  omega

end JainFirst.NativeInterface.V2

namespace JainFirst.NativeInterface.V2

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Actual continuous restrictions of solutions, before conformal quotienting. -/
def surfaceSolutionMap (P : SurfaceProblem (I := I) (M := M) (O := O))
    (u : P.Solutions (form := form) (L := L)) : C(P.surface, M) :=
  ⟨fun w ↦ u.val w, continuousOn_iff_continuous_domRestrict.mp u.property.1.continuousOn⟩

/-- Maps differing only outside the native surface are the same solution. Conformal
normalization is an additional domain-family obligation in each milestone. -/
def surfaceSolutionSetoid (P : SurfaceProblem (I := I) (M := M) (O := O)) :
    Setoid (P.Solutions (form := form) (L := L)) :=
  Setoid.ker (surfaceSolutionMap (L := L) (form := form) P)

/-- Exact native unbroken solution carrier in a fixed normalized decorated domain. -/
abbrev SurfaceModuli (P : SurfaceProblem (I := I) (M := M) (O := O)) :=
  Quotient (surfaceSolutionSetoid (form := form) (L := L) P)

/-- Compact-open topology on the actual restrictions, before its native quotient. -/
instance surfaceSolutionTopology (P : SurfaceProblem (I := I) (M := M) (O := O)) :
    TopologicalSpace (P.Solutions (form := form) (L := L)) :=
  .induced (surfaceSolutionMap (form := form) (L := L) P) inferInstance

/-- The normalized quotient carries the quotient of its actual map topology. -/
instance surfaceModuliTopology (P : SurfaceProblem (I := I) (M := M) (O := O)) :
    TopologicalSpace (SurfaceModuli (form := form) (L := L) P) := inferInstance

/-- Every native solution is in a genuine completed zero chart in its native topology.
No free source/target spaces or arbitrary derivatives are quantified over. -/
def SurfaceAnalyticAcceptance (P : SurfaceProblem (I := I) (M := M) (O := O))
    (branes : O → BraneData I M) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (δ : ℝ) (parameters : ℕ) : Prop :=
  AdmissibleExponent p ∧ 0 < δ ∧
  ∀ u : P.Solutions (form := form) (L := L),
    ∃ (S : SobolevData) (planes : O → ℂ → Submodule ℝ E),
    ∃ (U core : Set (SurfaceW1p S P.surface P.interior P.side planes p ×
        (Fin parameters → ℝ)))
      (map : (SurfaceW1p S P.surface P.interior P.side planes p ×
        (Fin parameters → ℝ)) → ℂ → M)
      (frame : ∀ q w, TangentSpace I (map q w) ≃L[ℝ] E)
      (f : (SurfaceW1p S P.surface P.interior P.side planes p ×
        (Fin parameters → ℝ)) → Lp E p (surfaceMeasure S P.interior)),
      SurfaceNormRealization P S δ ∧
      SurfaceSectionRealization (form := form) (L := L) P S planes p parameters U core
        map frame f ∧
      (∀ q ∈ core, ∀ a w, w ∈ P.side a → ∀ v,
        frame q w v ∈ planes a w ↔ (branes a).TangentAt (map q w) v) ∧
      (∀ a, (P.side a).Nonempty → ∃ (γ : ℝ → ℂ)
        (trace : SurfaceW1p S P.surface P.interior P.side planes p →L[ℝ]
          Lp E p (volume.restrict (Ioo (0 : ℝ) 1))),
        γ '' Ioo (0 : ℝ) 1 = P.side a ∧
        ∀ (ξ : ℂ → E) (v : SurfaceW1p S P.surface P.interior P.side planes p),
          ContDiffOn ℝ ∞ ξ P.surface →
          (v.val : ℂ → E × E × E) =ᵐ[surfaceMeasure S P.interior]
            surfaceJet S P.surface ξ →
          (trace v : ℝ → E) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun t ↦ ξ (γ t))) ∧
      ∃ e : OpenPartialHomeomorph {q // f q = 0} (SurfaceModuli (form := form) (L := L) P),
        e.source = {q | q.val ∈ U} ∧ Quotient.mk _ u ∈ e.target ∧
        ∀ q, ∀ _hq : q ∈ U, ∀ hf : f q = 0,
          ∃ v : P.Solutions (form := form) (L := L), EqOn v.val (map q) P.surface ∧
            e ⟨q, hf⟩ = Quotient.mk _ v

end JainFirst.NativeInterface.V2

namespace JainFirst.NativeInterface.V2

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Exact Hamiltonian chord/end realization on marked and annular domains. -/
def SurfaceEndRealization (D : Geometry (form := form) L)
    (P : SurfaceProblem (I := I) (M := M) (O := O)) : Prop :=
  ∀ i, ∃ chord : D.Generators (P.lowerLabel i) (P.upperLabel i),
    chord.val = P.ends i ∧
    ContDiffOn ℝ ∞ (P.endChart i) (Floer.endHalfStrip (P.outgoing i)) ∧
    InjOn (P.endChart i) (Floer.endHalfStrip (P.outgoing i)) ∧
    MapsTo (P.endChart i) (Floer.endHalfStrip (P.outgoing i)) P.surface ∧
    (∀ q ∈ interior (Floer.endHalfStrip (P.outgoing i)),
      fderiv ℝ (P.endChart i) q (0, 1) =
        Complex.I * fderiv ℝ (P.endChart i) q (1, 0) ∧
      fderiv ℝ (P.endChart i) q (1, 0) ≠ 0) ∧
    TendstoUniformlyOn (fun s (t : Floer.ChordInterval) ↦ P.endChart i (s, t))
      (fun _ ↦ P.puncture i) (Floer.endFilter (P.outgoing i)) univ ∧
    (∀ s, (s, (0 : ℝ)) ∈ Floer.endHalfStrip (P.outgoing i) →
      P.endChart i (s, 0) ∈ P.side (P.lowerLabel i) ∧
      P.endChart i (s, 1) ∈ P.side (P.upperLabel i)) ∧
    ∀ q ∈ Floer.endHalfStrip (P.outgoing i), ∀ v : ℝ × ℝ, ∀ x,
      let w := P.endChart i q
      let tangent := fderivWithin ℝ (P.endChart i)
        (Floer.endHalfStrip (P.outgoing i)) q v
      tangent.re * P.hamiltonianReal w x + tangent.im * P.hamiltonianImag w x =
        v.2 * (D.pairData (P.lowerLabel i) (P.upperLabel i)).hamiltonian (q.2, x) ∧
      (P.complexStructure w).toEndomorphism x =
        (D.pairData (P.lowerLabel i) (P.upperLabel i)).complexStructure.tangentEndomorphism
          (q.2, x)

/-- The source-dependent almost complex coefficients are jointly smooth in actual
source and target coordinates, not just separately smooth for each source point. -/
def SurfaceProblem.CoefficientsSmooth
    (P : SurfaceProblem (I := I) (M := M) (O := O)) : Prop :=
  ∀ x : M, ContDiffOn ℝ ∞
    (fun q : ℂ × E ↦ inTangentCoordinates I I id id
      ((P.complexStructure q.1).toEndomorphism) x ((extChartAt I x).symm q.2))
    (P.surface ×ˢ (extChartAt I x).target)

/-- Every decorated component belongs to an actual marked-disc or annular domain
family with the same native ends and boundary data. A free component system cannot
insert phantom sources or unrelated equations into the full carrier. -/
def ComponentSystemRealization (D : Geometry (form := form) L)
    (J : O → SmoothAlmostComplexStructure I M) {A : Type}
    (P : A → SurfaceProblem (I := I) (M := M) (O := O)) : Prop :=
  ∀ t, ∃ (n b i : ℕ) (d : MarkedDomain n b i) (r : ℝ),
    DomainRealization (form := form) (P t) d r ∧ (P t).CoefficientsSmooth ∧
    SurfaceEndRealization D (P t) ∧
    (∀ a w, w ∈ (P t).side a →
      ((P t).complexStructure w).toEndomorphism = (J a).toEndomorphism) ∧
    (∀ w ∈ (P t).boundaryMarks, w ∈ (P t).surface \ (P t).interior) ∧
    (∀ w ∈ (P t).interiorMarks, w ∈ (P t).interior) ∧
    ∀ k, (P t).constraintPoint k ∈ (P t).surface

/-- One admissible weight and the realized end gaps work for all decorated solutions. -/
def SurfaceDecayAcceptance
    (P : SurfaceProblem (I := I) (M := M) (O := O)) (δ : ℝ)
    (gap : Fin P.endCount → ℝ) : Prop :=
  (∀ i, AdmissibleWeight δ (gap i)) ∧
    ∀ u : P.Solutions (form := form) (L := L), ∀ i rate, δ < rate → rate < gap i →
      ∀ y : M, ∀ K : Set ℝ, IsCompact K → K ⊆ Icc 0 1 →
      (∀ t ∈ K, P.ends i (Floer.chordParameter t) ∈ (extChartAt I y).source) →
      ∀ k : ℕ, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ K →
        (if P.outgoing i then s ≤ -R else R ≤ s) →
        u.val (P.endChart i (s, t)) ∈ (extChartAt I y).source ∧
        ‖iteratedFDerivWithin ℝ k (fun q : ℝ × ℝ ↦
          extChartAt I y (u.val (P.endChart i q)) -
            extChartAt I y (P.ends i (Floer.chordParameter q.2)))
          (Floer.endHalfStrip (P.outgoing i)) (s, t)‖ ≤ C * Real.exp (-rate * |s|)

end JainFirst.NativeInterface.V2
