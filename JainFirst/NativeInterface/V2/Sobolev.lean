module

public import JainFirst.NativeInterface.V2.Data
public import JainFirst.NativeInterface.Sobolev
public import JainFirst.NativeInterface.Ends
public import JainFirst.GluingSpliceSpectral

/-!
# V2 weighted geometric realizations

V1 map: `EndW1p`, `endNorm`, `AdmissibleExponent`, `AdmissibleWeight`, `SobolevData`,
`SobolevData.measure`, `SobolevData.Valid`, `CylindricalOnEnds`, `weightedJet`,
`polygonCore`, `PolygonW1p`, `PolygonLp`, `polygonNorm`, its completeness instance and
`polygonNorm_eq` are unchanged, re-exported. `ChordDecayAcceptance` is superseded below.

A norm model is accepted only with actual bundle frames, smooth core identification,
bounded traces and the literal cylindrical norm. No intrinsic weak completion is assumed
to have been constructed by defining this predicate. Zero-dimensional substitutes fail
`CompletionRealization` whenever the actual completion is nontrivial; in a zero-rank
ambient manifold, or at an empty solution locus, unconditional rejection is false.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

variable {W B F T : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Source and target are boundedly isomorphic to the specified geometric completions. -/
def CompletionRealization (source : B →L[ℝ] W) (target : F →L[ℝ] T) : Prop :=
  Function.Bijective source ∧ Function.Bijective target ∧
    ∃ (e : B ≃L[ℝ] W) (f : F ≃L[ℝ] T),
      e.toContinuousLinearMap = source ∧ f.toContinuousLinearMap = target

/-- A collapsed source cannot present a nontrivial actual Sobolev completion. -/
theorem not_completionRealization_of_subsingleton [Subsingleton B] [Nontrivial W]
    (source : B →L[ℝ] W) (target : F →L[ℝ] T) :
    ¬ CompletionRealization source target := by
  intro h
  have : Subsingleton W := Function.Surjective.subsingleton h.1.2
  exact not_subsingleton W inferInstance

/-- The gluing norms are uniformly comparable in both directions on the entire family. -/
def UniformNormComparison {P : Type} (U : Set P) (norm₁ norm₂ : P → W → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p ∈ U, ∀ v,
    norm₁ p v ≤ C * norm₂ p v ∧ norm₂ p v ≤ C * norm₁ p v

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n}

/-- Frames are isomorphisms of the actual pullback tangent fibres, not free planes. -/
abbrev BundleFrame (u : ℂ → M) := ∀ z, TangentSpace I (u z) ≃L[ℝ] E

/-- The framed boundary condition is exactly the image of the actual brane tangents. -/
def BoundaryFrameRealization (b : Fin (n + 1) → BraneData I M) (u : ℂ → M)
    (frame : BundleFrame (I := I) u) (F : Fin (n + 1) → ℂ → Submodule ℝ E) : Prop :=
  ∀ i z, z ∈ d.side i → ∀ v : TangentSpace I (u z),
    frame z v ∈ F i z ↔ (b i).TangentAt (u z) v

/-- Actual smooth-core traces extend boundedly to the completed jet space.
The trace target uses arclength in the chosen boundary parametrization `γ`. -/
def TraceRealization (S : SobolevData) (F : Fin (n + 1) → ℂ → Submodule ℝ E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : ℝ → ℂ) (i : Fin (n + 1))
    (trace : PolygonW1p S d F p →L[ℝ] Lp E p (volume.restrict (Ioo (0 : ℝ) 1))) : Prop :=
  (γ '' Ioo (0 : ℝ) 1 = d.side i) ∧
    ∀ (ξ : ℂ → E) (v : PolygonW1p S d F p),
      ContDiffOn ℝ ∞ ξ d.surface →
      (v.val : ℂ → E × E × E) =ᵐ[S.measure] weightedJet S d ξ →
      (trace v : ℝ → E) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun t ↦ ξ (γ t))

/-- The actual norm data and frames are required together, with a fixed finite exponent. -/
def SobolevRealization (D : Perturbation (form := form) d) (S : SobolevData)
    (δ gap : ℝ) (p : ℝ≥0∞) (b : Fin (n + 1) → BraneData I M)
    (u : ℂ → M) (frame : BundleFrame (I := I) u)
    (F : Fin (n + 1) → ℂ → Submodule ℝ E) : Prop :=
  AdmissibleExponent p ∧ AdmissibleWeight δ gap ∧ S.Valid d ∧
    CylindricalOnEnds D S δ ∧ BoundaryFrameRealization (d := d) b u frame F ∧
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u d.surface ∧
    (∃ C : ℝ, 0 < C ∧ ∀ z ∈ d.surface, ∀ v : TangentSpace I (u z),
      ‖frame z v‖ ≤ C * ‖tangentSpaceCastModel I (u z) v‖ ∧
        ‖tangentSpaceCastModel I (u z) v‖ ≤ C * ‖frame z v‖) ∧
    (∀ (ξ : ℂ → E), ContDiffOn ℝ ∞ ξ d.surface →
      ContMDiffOn 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, E)) ∞
        (fun z ↦ Bundle.TotalSpace.mk' E (u z) ((frame z).symm (ξ z))) d.surface)

/-- A fixed rate strictly between the chosen weight and the actual spectral gap works
for every native solution. `gap` must additionally satisfy the spectral inequality below. -/
def ChordDecayAcceptance (D : PairData (form := form)) {L₀ L₁ : Set M}
    (input output : Chord D L₀ L₁) (δ gap : ℝ) : Prop :=
  AdmissibleWeight δ gap ∧ ∀ rate, δ < rate → rate < gap →
    ∀ u : Strip input output, ExponentialChordAsymptotics D u rate

/-- The asserted gap is a coercive lower bound for the actual framed end operator. -/
def SpectralGapRealization {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : (ℝ → V) → ℝ → V) (F₀ F₁ : Submodule ℝ V) (gap : ℝ) : Prop :=
  0 < gap ∧ ∀ v : ℝ → V, ContDiffOn ℝ 1 v (Icc 0 1) →
    v 0 ∈ F₀ → v 1 ∈ F₁ →
      gap ^ 2 * (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) ≤
        ∫ t in Icc (0 : ℝ) 1, ‖A v t‖ ^ 2

/-- Polygon ends use the same fixed weight and all end gaps, including the boundary. -/
def PolygonDecayAcceptance (D : Perturbation (form := form) d)
    (labels : Fin (n + 1) → Set M) (ends : Fin (n + 1) → C(Floer.ChordInterval, M))
    (δ : ℝ) (gap : Fin (n + 1) → ℝ) : Prop :=
  (∀ i, AdmissibleWeight δ (gap i)) ∧
    ∀ u : Polygon D labels ends, ∀ i rate, δ < rate → rate < gap i →
      ∀ x₀ : M, ∀ K : Set ℝ, IsCompact K → K ⊆ Icc 0 1 →
      (∀ t ∈ K, ends i (Floer.chordParameter t) ∈ (extChartAt I x₀).source) →
      ∀ k : ℕ, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ K →
        (if i = 0 then s ≤ -R else R ≤ s) →
        u.toFun ((D.endChart i).toFun (s, t)) ∈ (extChartAt I x₀).source ∧
        ‖iteratedFDerivWithin ℝ k
          (fun z : ℝ × ℝ ↦ extChartAt I x₀ (u.toFun ((D.endChart i).toFun z)) -
            extChartAt I x₀ (ends i (Floer.chordParameter z.2)))
          (Floer.endHalfStrip (decide (i = 0))) (s, t)‖ ≤ C * Real.exp (-rate * |s|)

/-- The strengthened rate condition supplies a single usable rate above the weight. -/
theorem ChordDecayAcceptance.exists_rate {D : PairData (form := form)} {L₀ L₁ : Set M}
    {input output : Chord D L₀ L₁} {δ gap : ℝ}
    (h : ChordDecayAcceptance D input output δ gap) :
    ∃ rate, δ < rate ∧ rate < gap ∧
      ∀ u : Strip input output, ExponentialChordAsymptotics D u rate := by
  obtain ⟨rate, hδ, hgap⟩ := exists_between h.1.2
  exact ⟨rate, hδ, hgap, h.2 rate hδ hgap⟩

end JainFirst.NativeInterface.V2
