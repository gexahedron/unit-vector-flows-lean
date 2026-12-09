module

public import JainFirst.Floer.V5.Cards.MorseFlows
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.ModelTransport
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.EuclideanMetric
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V5.GeometricPremises
import all JainFirst.Floer.V5.Cards.MorseFlows
import all JainFirst.Floer.V2.GraphCountConstruction
import all TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
import all TauCeti.Geometry.Manifold.Morse.PseudoGradient.ModelTransport

/-!
# Adapted pure fields for the common native flow datum

An arbitrary smooth metric need not make its negative gradient linear in Morse charts.
FLOW uses the stronger adapted-pseudo-gradient condition in its pure breaking theorems.
Here a metric Euclidean in Morse charts on the canonical boundaryless model is pulled
back to the original atlas. One common family satisfies smoothness, the exact metric
equation, V5.1 coherence and adaptedness on every support. No Morse--Smale condition or
joint disc-incidence transversality is inferred from adaptedness.
-/

public noncomputable section

open Bundle Function Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

section CompactManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- A metric and an adapted pure field on the original arbitrary-model manifold, with
the exact negative-gradient equation for that metric. -/
theorem exists_metric_adapted_pseudoGradient {f : M → ℝ} (hf : IsMorse I f) :
    ∃ (b : ContMDiffRiemannianMetric I ∞ E (fun p : M ↦ TangentSpace I p))
      (A : (p : M) → TangentSpace I p),
      BoundarylessModel.IsAdaptedPseudoGradient I f A ∧
        ∀ p v, b.inner p (A p) v = -(mfderiv I 𝓘(ℝ) f p v) := by
  let : CompactSpace (BoundarylessModel I M) := (BoundarylessModel.homeomorph I M).compactSpace
  let : T2Space (BoundarylessModel I M) := (BoundarylessModel.homeomorph I M).t2Space
  let e := BoundarylessModel.diffeomorph I (M := M) ∞
  let f' := f ∘ (BoundarylessModel.homeomorph I M).symm
  have hf' : IsMorse 𝓘(ℝ, E) f' := (BoundarylessModel.isMorse_iff I f).2 hf
  obtain ⟨b, hb⟩ := hf'.exists_contMDiffRiemannianMetric_isAdaptedPseudoGradient_neg_mgradient
  let : RiemannianBundle
      (fun p : BoundarylessModel I M ↦ TangentSpace 𝓘(ℝ, E) p) :=
    ⟨b.toRiemannianMetric⟩
  let A' := fun p ↦ -Manifold.mgradient 𝓘(ℝ, E) f' p
  let A := VectorField.mpullback I 𝓘(ℝ, E) (BoundarylessModel.homeomorph I M) A'
  have he : ContMDiff I 𝓘(ℝ, E) (∞ + 1) e := by simpa using e.contMDiff
  let b' := b.pullback e he fun p ↦ (e.isInvertible_mfderiv (by simp)).injective
  refine ⟨b', A, ?_, ?_⟩
  · change IsAdaptedPseudoGradient f' (BoundarylessModel.transportVectorField I A)
    rw [show BoundarylessModel.transportVectorField I A = A' from
      BoundarylessModel.transportVectorField_mpullback I A']
    exact hb
  · intro p v
    have hA : mfderiv I 𝓘(ℝ, E) e p (A p) = A' (e p) :=
      e.mfderiv_apply_mpullback (by simp) A' p
    rw [ContMDiffRiemannianMetric.pullback_inner, hA]
    change b.inner (e p) (-Manifold.mgradient 𝓘(ℝ, E) f' (e p))
      (mfderiv I 𝓘(ℝ, E) e p v) = _
    rw [← b.inner_eq, inner_neg_left, Manifold.inner_mgradient]
    have hcomp : f' ∘ e = f := by
      funext q
      exact congrArg f (e.symm_apply_apply q)
    have hd := mfderiv_comp p (hf'.contMDiff.mdifferentiable (by simp) (e p))
      (e.mdifferentiable (by simp) p)
    rw [hcomp] at hd
    exact congrArg Neg.neg (congrArg (fun L ↦ L v) hd.symm)

end CompactManifold

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)

/-- The same native flow datum simultaneously satisfies the three elementary cards and
the adaptedness premise used by FLOW. Morse--Smale transversality remains open. -/
theorem exists_smooth_morse_coherent_adapted_flows (hm : MorseAdmissible D.morse) :
    ∃ F : FlowData (V := V) (E := E),
      SmoothFlows F ∧ MorseFlows D F ∧ V5_1.FlowCoherence F ∧
      ∀ X : Option V2.Label, BoundarylessModel.IsAdaptedPseudoGradient
        (braneModel V E (V2.decoration X)) (D.morse.function _) (F.pure X) := by
  have h (X : V2.Label) := exists_metric_adapted_pseudoGradient (hm X).1
  choose b A hA hb using h
  refine ⟨supportFlowData A, ?_, ?_, supportFlowData_coherent A,
    fun X ↦ hA (V2.decoration X)⟩
  · refine ⟨fun X ↦ (hA _).contMDiff, ?_⟩
    intro n X S p
    exact (hA _).contMDiff.comp contMDiff_snd
  · refine ⟨fun X ↦ (b X).inner, fun X ↦ (b X).contMDiff,
      fun X ↦ (b X).symm, fun X ↦ (b X).pos, ?_, ?_⟩
    · intro X p v
      exact hb _ p v
    · intro n X S p
      exact ⟨1, zero_lt_one, fun _ _ a v ↦ hb _ a v⟩

end JainFirst.Floer.V5
