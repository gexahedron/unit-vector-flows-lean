module

public import JainFirst.NativeInterface.PolygonEndJet
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Genuine compactly supported polygon tests from one cylinder

A smooth test with compact support in the interior of an actual half-strip
pushes forward to a globally smooth test supported in the interior of the
disc. It satisfies every moving brane trace condition by vanishing near
the boundary.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Floer.StripLikeEnd

variable {n : ℕ} {d : PolygonDomain n} {i : Fin (n + 1)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A test in the interior strip coordinates, extended by zero in the disc. -/
def pushInteriorTest (a : StripLikeEnd d i) (η : ℂ → V) : ℂ → V :=
  (a.complexFun '' coordinateInterior i).indicator (η ∘ invFunOn a.complexFun (coordinateInterior i))

omit [NormedSpace ℝ V] in
theorem pushInteriorTest_comp (a : StripLikeEnd d i) (η : ℂ → V)
    {z : ℂ} (hz : z ∈ coordinateInterior i) :
    a.pushInteriorTest η (a.complexFun z) = η z := by
  have hInj : InjOn a.complexFun (coordinateInterior i) := a.injOn_complexFun.mono interior_subset
  rw [pushInteriorTest, indicator_of_mem (mem_image_of_mem _ hz), Function.comp_apply,
    hInj.leftInvOn_invFunOn hz]

/-- The pushforward is an actual smooth disc test with support in the image
of the given compact cylinder support. -/
theorem pushInteriorTest_smooth_support (a : StripLikeEnd d i) {η : ℂ → V}
    (hη : ContDiff ℝ ∞ η) {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ coordinateInterior i) (hsupport : tsupport η ⊆ K) :
    ContDiff ℝ ∞ (a.pushInteriorTest η) ∧
      IsCompact (a.complexFun '' K) ∧
      a.complexFun '' K ⊆ openDisc ∧
      tsupport (a.pushInteriorTest η) ⊆ a.complexFun '' K := by
  let U := coordinateInterior i
  let W := a.complexFun '' U
  have hW : IsOpen W := a.isOpen_coordinateImage
  have hInj : InjOn a.complexFun U := a.injOn_complexFun.mono interior_subset
  have hK' : IsCompact (a.complexFun '' K) :=
    hK.image_of_continuousOn (a.differentiableOn_complexFun.continuousOn.mono hKsub)
  have hsupp : tsupport (a.pushInteriorTest η) ⊆ a.complexFun '' K := by
    apply closure_minimal _ hK'.isClosed
    intro v hv
    have hn : a.pushInteriorTest η v ≠ 0 := hv
    have hvW : v ∈ W := by
      by_contra hnot
      exact hn (indicator_of_notMem hnot _)
    let q := invFunOn a.complexFun U v
    have hq : a.complexFun q = v := invFunOn_eq hvW
    have hηq : η q ≠ 0 := by
      rw [pushInteriorTest, indicator_of_mem hvW] at hn
      exact hn
    exact ⟨q, hsupport (subset_tsupport η hηq), hq⟩
  refine ⟨contDiff_iff_contDiffAt.2 ?_, hK', (image_mono hKsub).trans
    a.mapsTo_complexFun_interior.image_subset, hsupp⟩
  intro v
  by_cases hv : v ∈ W
  · have hinv : DifferentiableOn ℂ (invFunOn a.complexFun U) W :=
      a.differentiableOn_complexFun.invFunOn isOpen_interior hInj
    have hInv : ContDiffAt ℝ ∞ (invFunOn a.complexFun U) v :=
      (((hinv.analyticAt (hW.mem_nhds hv)).restrictScalars (𝕜 := ℝ))).contDiffAt
    have hcomp : ContDiffAt ℝ ∞ (η ∘ invFunOn a.complexFun U) v :=
      hη.contDiffAt.comp v hInv
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [hW.mem_nhds hv] with q hq
    exact indicator_of_mem hq _
  · have hv' : v ∉ tsupport (a.pushInteriorTest η) := fun h ↦ hv ((image_mono hKsub) (hsupp h))
    apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (a.pushInteriorTest η)).isOpen_compl.mem_nhds hv'] with q hq
    exact image_eq_zero_of_notMem_tsupport hq

end JainFirst.Floer.StripLikeEnd
