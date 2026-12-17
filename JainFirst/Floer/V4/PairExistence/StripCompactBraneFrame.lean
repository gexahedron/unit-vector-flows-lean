module

public import JainFirst.Floer.Strip
public import JainFirst.Floer.V4.PairExistence.OrientedPathFrame
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! A genuine compactified boundary path of an embedded oriented brane carries a continuous positively oriented ambient tangent frame. -/

public noncomputable section

open Bundle Function Manifold Module Set
open scoped Manifold

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {F H N M E ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I 1 N] [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Lift the whole compactified edge to the given parametrization and select one
positive frame along it. The ambient frame is the derivative of the actual
embedded parametrization, evaluated on those ordered basis vectors. -/
theorem exists_oriented_compact_stripBraneFrame
    (o : TauCeti.Manifold.Orientation I N ι) (B : N → M) (hB : Topology.IsEmbedding B)
    (j : M → E) (hj : ContMDiff I 𝓘(ℝ, E) 1 (j ∘ B))
    (u : C(ChordInterval, M)) (hu : ∀ t, u t ∈ range B) :
    ∃ (p : C(ChordInterval, N)) (β : ∀ t, Basis ι ℝ (TangentSpace I (p t))),
      (∀ t, B (p t) = u t) ∧ (∀ t, (β t).orientation = o.orientationAt (p t)) ∧
      Continuous (fun t ↦ (show (ι → ℝ) →L[ℝ] E from (mfderiv I 𝓘(ℝ, E) (j ∘ B) (p t)).comp
        (β t).equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap)) := by
  let : ContractibleSpace ChordInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let : PreconnectedSpace ChordInterval := Subtype.preconnectedSpace (convex_Icc (0 : ℝ) 1).isPreconnected
  let : Nonempty ChordInterval := ⟨chordStart⟩
  let w : C(ChordInterval, range B) := ⟨fun t ↦ ⟨u t, hu t⟩, u.continuous.subtype_mk _⟩
  let e := hB.toHomeomorph
  let p : C(ChordInterval, N) := ⟨fun t ↦ e.symm (w t), e.symm.continuous.comp w.continuous⟩
  have hp (t : ChordInterval) : B (p t) = u t :=
    congrArg Subtype.val (e.apply_symm_apply (w t))
  obtain ⟨β, hβ, hV⟩ := exists_continuous_oriented_bundleFrame p o.toVectorBundleOrientation o.card_eq
  refine ⟨p, β, hp, fun t ↦ (hβ t).trans (o.toVectorBundleOrientation_apply (p t)),
    continuous_clm_apply.2 fun a ↦ ?_⟩
  have hBase : Continuous (fun t : ChordInterval ↦ (t, a)) := continuous_id.prodMk continuous_const
  have hT := (hj.continuous_tangentMap le_rfl).comp (hV.comp hBase)
  have hModel := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous.comp hT
  exact hModel.snd

end JainFirst.Floer.V4

