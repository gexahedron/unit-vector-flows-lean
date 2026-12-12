module

public import JainFirst.Unconditional.FixedContinuationEnergy.Brane
import all Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Continuity of the derivative in the brane variable of a smooth
one-parameter family, read in the actual tangent bundles. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

open Bundle

variable {E H W K N M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace K]
  {J : ModelWithCorners ℝ W K} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
theorem slice_derivative {F : ℝ × N → M}
    (h : ContMDiff (𝓘(ℝ).prod J) I ∞ F) (t : ℝ) (x : N) (v : TangentSpace J x) :
    mfderiv J I (fun y ↦ F (t,y)) x v =
      mfderiv (𝓘(ℝ).prod J) I F (t,x) (0,v) := by
  let k := fun y : N ↦ (t,y)
  have hk : MDifferentiableAt J (𝓘(ℝ).prod J) k x :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  change mfderiv J I (F ∘ k) x v = _
  rw [mfderiv_comp _ (h.mdifferentiable (by simp) _) hk]
  have hd : mfderiv J (𝓘(ℝ).prod J) k x =
      (mfderiv J 𝓘(ℝ) (fun _ : N ↦ t) x).prod (mfderiv J J id x) :=
    mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id
  rw [hd, mfderiv_const, mfderiv_id]
  rfl

theorem slice_continuous {F : ℝ × N → M}
    (h : ContMDiff (𝓘(ℝ).prod J) I ∞ F) (U : Set (ℝ × N))
    (v : ∀ p : ℝ × N, TangentSpace J p.2)
    (hv : ContinuousOn (fun p ↦ (⟨p.2,v p⟩ : TangentBundle J N)) U) :
    ContinuousOn (fun p : ℝ × N ↦ (⟨F p,mfderiv J I (fun y ↦ F (p.1,y)) p.2 (v p)⟩ :
      TangentBundle I M)) U := by
  have ht : Continuous (fun p : ℝ × N ↦ (⟨p.1,0⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
    (contMDiff_zeroSection (IB := 𝓘(ℝ)) (F := ℝ) ℝ (TangentSpace 𝓘(ℝ))
      (n := ∞)).continuous.comp continuous_fst
  have hin := (contMDiff_equivTangentBundleProd_symm (n := ∞)
    (I := 𝓘(ℝ)) (M := ℝ) (I' := J) (M' := N)).continuous.comp_continuousOn
      (ht.continuousOn.prodMk hv)
  refine ((h.continuous_tangentMap (by simp)).comp_continuousOn hin).congr fun p _ ↦ ?_
  rw [slice_derivative h]
  rfl

end JainFirst.Unconditional.FixedContinuationEnergy
