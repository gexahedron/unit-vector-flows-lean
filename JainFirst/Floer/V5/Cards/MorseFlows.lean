module

public import JainFirst.Floer.V5_1.FlowCoherence
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import all JainFirst.Floer.V5.GeometricPremises
import all JainFirst.Floer.V5_1.FlowCoherence

/-!
# Smooth coherent negative-gradient fields on the actual branes

A single smooth metric on each parameter manifold gives a field for each geometric
support. Reading that field at every port satisfies all four V5.1 flow-coherence
equations. The perturbation is zero, hence compact in time. This discharges the
smoothness, metric and coherence predicates simultaneously for every smooth Morse
datum. It does not assert transversality of stable manifolds or evaluation incidence.
-/

public noncomputable section

open Bundle Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

variable {V E : Type} [Fintype V] [Fintype E]

/-- A smooth positive symmetric metric on each actual brane parameter manifold. -/
abbrev BraneMetrics (V E : Type) [Fintype V] [Fintype E] :=
  ∀ X : V2.Label, ContMDiffRiemannianMetric (braneModel V E X) ∞
    (braneModelSpace V E X) (fun p : braneSpace V E X ↦ TangentSpace (braneModel V E X) p)

/-- Smooth metrics exist on all the compact brane parameter spaces. -/
theorem nonempty_braneMetrics : Nonempty (BraneMetrics V E) := by
  have h (X : V2.Label) := nonempty_contMDiffRiemannianMetric
    (IB := braneModel V E X) (n := ⊤) (F := braneModelSpace V E X)
    (E := fun p : braneSpace V E X ↦ TangentSpace (braneModel V E X) p)
  exact ⟨fun X ↦ Classical.choice (h X)⟩

/-- A support-indexed family of fields read identically at all ports and decorations. -/
def supportFlowData
    (A : ∀ X : V2.Label, (p : braneSpace V E X) → TangentSpace (braneModel V E X) p) :
    FlowData (V := V) (E := E) where
  pure X := A (V2.decoration X)
  vector _ X S p _ := A (V2.decoration (S.left X p))

private theorem fields_heq
    (A : ∀ X : V2.Label, (p : braneSpace V E X) → TangentSpace (braneModel V E X) p)
    {X Y : V2.Label} (h : X = Y) : HEq (A X) (A Y) := by
  cases h
  rfl

/-- Support-indexed autonomous fields obey the exact V5.1 breaking and restriction equations. -/
theorem supportFlowData_coherent
    (A : ∀ X : V2.Label, (p : braneSpace V E X) → TangentSpace (braneModel V E X) p) :
    V5_1.FlowCoherence (supportFlowData A) := by
  refine ⟨fun _ _ h ↦ fields_heq A h, fun _ _ _ _ _ _ ↦ rfl, ?_, ?_⟩
  · intro n X S v w i hS hvw s _
    apply fields_heq A
    have hv : v ≠ 0 := by
      rintro rfl
      rw [hS.1] at hvw
      cases hvw
    obtain ⟨w', i', hparent, -, -, hleft, -⟩ := hS.2.2.2.2.2.1 v hv
    have hpair : (⟨w', i'⟩ : Σ w, Fin (S.arity w)) = ⟨w, i⟩ :=
      Option.some.inj (hparent.symm.trans hvw)
    cases hpair
    change V2.decoration (X (S.position v 0)) =
      V2.decoration (X (S.position w ⟨i.val, by omega⟩))
    have hi : (⟨i.val, by omega⟩ : Fin (S.arity w + 1)) = i.castSucc := by
      apply Fin.ext
      rfl
    rw [hi]
    exact congrArg (V2.decoration ∘ X) hleft
  · intro n m X Y S T p q _ _ _ hindex hlabels s
    apply fields_heq A
    apply congrArg V2.decoration
    apply hlabels
    simpa using congrArg (fun i : ℕ ↦ i - 1) hindex

/-- The negative gradient is formed with the specified metric, shared across decorations. -/
def braneNegativeGradient (m : MorseData V E) (b : BraneMetrics V E) (X : V2.Label)
    (p : braneSpace V E X) : TangentSpace (braneModel V E X) p := by
  letI : RiemannianBundle
      (fun p : braneSpace V E X ↦ TangentSpace (braneModel V E X) p) :=
    ⟨(b X).toRiemannianMetric⟩
  exact -TauCeti.Manifold.mgradient (braneModel V E X) (m.function X) p

/-- Smoothness of the actual negative-gradient section for a smooth Morse function. -/
theorem contMDiff_braneNegativeGradient (m : MorseData V E) (b : BraneMetrics V E)
    (hm : MorseAdmissible m) (X : V2.Label) :
    ContMDiff (braneModel V E X) (braneModel V E X).tangent ∞
      (fun p ↦ (⟨p, braneNegativeGradient m b X p⟩ :
        TangentBundle (braneModel V E X) (braneSpace V E X))) := by
  let : RiemannianBundle
      (fun p : braneSpace V E X ↦ TangentSpace (braneModel V E X) p) :=
    ⟨(b X).toRiemannianMetric⟩
  let : IsManifold (braneModel V E X) ((∞ : ℕ∞ω) + 1) (braneSpace V E X) := by
    simpa using (inferInstance : IsManifold (braneModel V E X) ∞ (braneSpace V E X))
  exact TauCeti.Manifold.contMDiff_neg_mgradient (by simpa using (hm X).1.contMDiff)

/-- The negative-gradient equation uses exactly the derivative occurring in `MorseFlows`. -/
theorem braneMetric_negativeGradient (m : MorseData V E) (b : BraneMetrics V E)
    (X : V2.Label) (p : braneSpace V E X) (v : TangentSpace (braneModel V E X) p) :
    (b X).inner p (braneNegativeGradient m b X p) v =
      -(mfderiv (braneModel V E X) 𝓘(ℝ) (m.function X) p v) := by
  let : RiemannianBundle
      (fun p : braneSpace V E X ↦ TangentSpace (braneModel V E X) p) :=
    ⟨(b X).toRiemannianMetric⟩
  change inner ℝ (-TauCeti.Manifold.mgradient (braneModel V E X) (m.function X) p) v = _
  rw [inner_neg_left, TauCeti.Manifold.inner_mgradient]
  rfl

/-- All edge and pure fields of the common negative-gradient datum are smooth. -/
theorem smoothFlows_negativeGradient (m : MorseData V E) (b : BraneMetrics V E)
    (hm : MorseAdmissible m) : SmoothFlows (supportFlowData (braneNegativeGradient m b)) := by
  refine ⟨fun X ↦ contMDiff_braneNegativeGradient m b hm _, ?_⟩
  intro n X S p
  exact (contMDiff_braneNegativeGradient m b hm _).comp contMDiff_snd

variable {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)

/-- The same metric proves the pure and eventual edge equations; every edge is already pure. -/
theorem morseFlows_negativeGradient (b : BraneMetrics V E) :
    MorseFlows D (supportFlowData (braneNegativeGradient D.morse b)) := by
  refine ⟨fun X ↦ (b X).inner, fun X ↦ (b X).contMDiff,
    fun X ↦ (b X).symm, fun X ↦ (b X).pos, ?_, ?_⟩
  · intro X p v
    exact braneMetric_negativeGradient D.morse b _ p v
  · intro n X S p
    exact ⟨1, zero_lt_one, fun _ _ a v ↦ braneMetric_negativeGradient D.morse b _ a v⟩

/-- The three elementary flow cards hold for one and the same datum and metric.
Morse--Smale transversality and regular treed counts remain separate obligations. -/
theorem exists_smooth_morse_coherent_flows (hm : MorseAdmissible D.morse) :
    ∃ F : FlowData (V := V) (E := E),
      SmoothFlows F ∧ MorseFlows D F ∧ V5_1.FlowCoherence F := by
  obtain ⟨b⟩ := nonempty_braneMetrics (V := V) (E := E)
  exact ⟨supportFlowData (braneNegativeGradient D.morse b),
    smoothFlows_negativeGradient D.morse b hm, morseFlows_negativeGradient D b,
    supportFlowData_coherent _⟩

end JainFirst.Floer.V5
