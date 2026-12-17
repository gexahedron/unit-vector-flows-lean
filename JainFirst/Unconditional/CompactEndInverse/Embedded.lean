module
public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain

public import JainFirst.Pairwise.CobordismFixedBoundaryTranslation
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
public import JainFirst.Analysis.SpatialChartTranslationKernel
public import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
import all JainFirst.Floer.StripCore
import all JainFirst.Analysis.SpatialChartMixedDifferential
import all JainFirst.Analysis.SpatialChartHamiltonianDifferential

/-! The inverse of the actual vertical derivative reads the two physical coefficients. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open JainFirst.Unconditional.RelativeIdentityRegularity

open Floer
open Floer.V4 (spatialAmbientStructure contDiffOn_spatialAmbientStructure
  spatialAmbientStructure_apply_inclusion)
open JainFirst.Analysis
open NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}


omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [I.Boundaryless] in
theorem compact_point_coefficients
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (A : StripData form)
    (X : ℝ × W → W)
    (hX : ∀ t x, X (t,i x) = mfderiv I 𝓘(ℝ,W) i x
      (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t,y)) x))
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E} (S : SpatialStripTube I (M := M) δ planes)
    {z : Point} (hz : z ∈ openStrip)
    {U : Set W} {r : W → M} (hU : IsOpen U) (hRange : range i ⊆ U)
    (hr : ContMDiffOn 𝓘(ℝ, W) I ∞ r U) (hLeft : LeftInverse r i)
    {x : E} (hx : x ∈ ball 0 S.radius)
    (R : W →L[ℝ] E) (hR : LeftInverse R (chartFibreFDeriv (i ∘ S.tube) z x)) :
    let Φ : Point × E → W := i ∘ S.tube
    let J := spatialAmbientStructure i r A.complexStructure
    (∀ a, S.pairPrincipalInFrame A z x a =
      R (J (z.2, Φ (z,x)) (chartFibreFDeriv Φ z x a))) ∧
    S.pairZerothResidualInFrame A z x = R (spatialChartPerturbedCRResidual Φ
      (fun y w ↦ J (y.2,w)) (fun y w ↦ X (y.2,w)) ds dt z x) := by
  intro Φ J
  let D : E →L[ℝ] W := mfderiv I 𝓘(ℝ,W) i (S.tube (z,x))
  let T := S.tube_frame z x hx
  let B : Point → M := fun w ↦ S.tube (w,x)
  let V : E → M := fun v ↦ S.tube (z,v)
  have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hn : closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ h ↦ Ioo_subset_Icc_self h)
  have hb : ContMDiffOn 𝓘(ℝ,Point) I ∞ B closedStrip :=
    S.tube_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn.contMDiffOn
      (fun _ h ↦ ⟨h,hx⟩)
  have hv : ContMDiffOn 𝓘(ℝ,E) I ∞ V (ball 0 S.radius) :=
    S.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn.contMDiffOn
      (fun _ h ↦ ⟨hc,h⟩)
  have hB (a : Point) : chartBaseFDeriv Φ z x a =
      D (mfderiv 𝓘(ℝ, Point) I B z a) := by
    have hh := mfderiv_comp_apply z (i.contMDiff.mdifferentiableAt (by simp))
      (((hb z hc).contMDiffAt hn).mdifferentiableAt (by simp)) a
    rw [mfderiv_eq_fderiv] at hh
    exact hh
  have hV (a : E) : chartFibreFDeriv Φ z x a = D (T.symm a) := by
    have hh := mfderiv_comp_apply x (i.contMDiff.mdifferentiableAt (by simp))
      (((hv x hx).contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)) a
    rw [mfderiv_eq_fderiv] at hh
    exact hh.trans (congrArg D (S.tube_frame_symm z x hx a).symm)
  have hD (a : E) : R (D a) = T a := by
    have he := hR (T a)
    rw [hV,T.symm_apply_apply] at he
    exact he
  have hJ (a : E) : J (z.2, Φ (z,x)) (D a) =
      D (A.complexStructure.tangentEndomorphism (z.2,S.tube (z,x)) a) :=
    spatialAmbientStructure_apply_inclusion i r A.complexStructure hU i.contMDiff hr
      (fun y _ ↦ hRange (mem_range_self y)) hLeft z.2 _ _
  have hF : X (z.2, Φ (z,x)) =
      D (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (z.2,y)) (S.tube (z,x))) :=
    hX z.2 _
  constructor
  · intro a
    rw [hV,hJ,hD,SpatialStripTube.pairPrincipalInFrame,dite_eq_left hx]
    rfl
  · change _ = R (chartBaseFDeriv Φ z x ds +
      J (z.2, Φ (z,x)) (chartBaseFDeriv Φ z x dt - X (z.2, Φ (z,x))))
    rw [hB,hB,hF,← map_sub,hJ,← map_add,hD,SpatialStripTube.pairZerothResidualInFrame,dite_eq_left hx]

end JainFirst.Pairwise
