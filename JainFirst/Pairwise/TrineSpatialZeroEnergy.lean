module

import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import JainFirst.Analysis.CompactRangeDerivativeLp
public import JainFirst.Native.StripAnalysis.SquareIntegrable
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
public import JainFirst.Pairwise.TrineSpatialFeatureL2
public import JainFirst.Pairwise.TrineSpatialResidualIdentification
public import JainFirst.Pairwise.TrineReindexedStrips
public import JainFirst.Floer.V4.PairExistence.SphereProductStripFiniteEnergy
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Pairwise.TrineReindexedStrips
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Square integrability of the actual displaced strip's ambient velocity

The same finite tube formula has bounded differential on its compact feature
and value ranges. Only the longitudinal feature derivative is used, together
with the true completed value derivative. No finite-energy hypothesis on the
displaced map enters this argument.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Features" => TrineSpatialFeatures

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
  {δ : ℝ} (S : SpatialStripTube I₃ (M := TrineProduct) δ
    (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))

local notation "planes" => trineSpatialPlanes u.map T (trineSpatialStripEdges u)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "χ" => trineSpatialResidualFeatureMap u.map T
local notation "Φ" => trineSpatialResidualAmbient u.map

/-- Smooth completed states have a square-integrable actual ambient
longitudinal derivative whenever the true reference feature derivative does. -/
theorem memLp_trineSpatialTube_ambient_longitudinal_two
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (hδ : 0 < δ) (b : StripW1p δ (planes) 4)
    (hb : b ∈ S.region)
    (hξ : ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → Fibre) Floer.closedStrip)
    (hχs : MemLp (fun w ↦ fderivWithin ℝ χ Floer.closedStrip w (1, 0)) 2 ν) :
    MemLp (fun w ↦ fderiv ℝ (trineSpatialInclusion ∘ stripMap (S.map b)) w (1, 0)) 2 ν := by
  let ξ : Point → Fibre := S.fullBoundedValue b
  let q : Point → Features × Fibre := fun w ↦ (χ w, ξ w)
  have ho : IsOpen (Floer.openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  have hχ : ContDiffOn ℝ 1 χ Floer.openStrip :=
    ((contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth).of_le (by simp)).mono
      (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hξi : ContDiffOn ℝ 1 ξ Floer.openStrip :=
    (hξ.of_le (by simp)).mono (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hχs' : MemLp (fun w ↦ fderiv ℝ χ w (1, 0)) 2 ν := by
    apply MemLp.ae_eq ?_ hχs
    filter_upwards [ae_restrict_mem ho.measurableSet] with w hw
    rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hw)]
  have hd : MemLp (fderiv ℝ ξ) 2 ν := by
    exact MemLp.ae_eq (S.coordinateWeakDerivative_ae_fderiv hδ.le b hξi)
      (memLp_unweightedStripDerivative_two hδ (planes) b)
  have hξs : MemLp (fun w ↦ fderiv ℝ ξ w (1, 0)) 2 ν := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ Fibre ((1, 0) : Point)).comp_memLp' hd
  have hqs : MemLp (fun w ↦ (fderiv ℝ χ w (1, 0), fderiv ℝ ξ w (1, 0))) 2 ν := by
    apply (hχs'.norm.add hξs.norm).of_le (hχs'.aestronglyMeasurable.prodMk hξs.aestronglyMeasurable)
    apply Eventually.of_forall
    intro w
    change max ‖fderiv ℝ χ w (1, 0)‖ ‖fderiv ℝ ξ w (1, 0)‖ ≤
      ‖‖fderiv ℝ χ w (1, 0)‖ + ‖fderiv ℝ ξ w (1, 0)‖‖
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  have hq : ContDiffOn ℝ 1 q Floer.openStrip := hχ.prodMk hξi
  have hqd : MemLp (fun w ↦ fderiv ℝ q w (1, 0)) 2 ν := by
    apply MemLp.ae_eq ?_ hqs
    filter_upwards [ae_restrict_mem ho.measurableSet] with w hw
    have hχd := (hχ.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hw)
    have hξd := (hξi.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hw)
    exact (DFunLike.congr_fun (hχd.hasFDerivAt.prodMk hξd.hasFDerivAt).fderiv (1, 0)).symm
  let K : Set (Features × Fibre) :=
    range (trineSpatialFeatures u.map T) ×ˢ closedBall 0 S.radius
  have hK : IsCompact K :=
    (isCompact_range (trineSpatialFeatures u.map T).continuous).prod (isCompact_closedBall 0 S.radius)
  have hqK : MapsTo q Floer.openStrip K := fun w _ ↦
    ⟨trineSpatialResidualFeatureMap_range_subset u T (mem_range_self w),
      ball_subset_closedBall (S.value_ball hb (closedStripValuePoint w))⟩
  have hcomp := memLp_fderiv_comp_apply_of_compact_range Φ (contDiff_trineSpatialResidualAmbient u.map)
    q Floer.openStrip ho hq K hK hqK (1, 0) 2 hqd
  have heq : EqOn (Φ ∘ q) (trineSpatialInclusion ∘ stripMap (S.map b)) Floer.closedStrip := by
    intro w hw
    change Φ (χ w, S.fullBoundedValue b w) = trineSpatialInclusion (stripMap (S.map b) w)
    rw [trineSpatialResidualAmbient_eq_tube u T S hTube, S.stripMap_eq_tube hb hw,
      S.fullBoundedValue_apply]
    exact congrArg (fun a ↦ trineSpatialInclusion (S.tube (w, S.value b a)))
      (Subtype.ext (closedStripValuePoint_coe hw))
  apply MemLp.ae_eq ?_ hcomp
  filter_upwards [ae_restrict_mem ho.measurableSet] with w hw
  have hloc : (Φ ∘ q) =ᶠ[𝓝 w] (trineSpatialInclusion ∘ stripMap (S.map b)) := by
    filter_upwards [stripClosed_mem_nhds hw] with z hz
    exact heq hz
  exact DFunLike.congr_fun hloc.fderiv_eq (1, 0)

/-- Finite ambient longitudinal energy gives finite geometric energy in
exactly the original tuple coordinates and for the original strip datum. -/
theorem trine_stripFiniteEnergy_of_longitudinal_memLp
    (q : C(ChordInterval × ChordInterval, TrineProduct))
    (hq : ContMDiffOn 𝓘(ℝ, Point) I₃ ∞ (stripMap q) Floer.closedStrip)
    (hEq : ∀ z ∈ Floer.openStrip,
      mfderiv 𝓘(ℝ, Point) I₃ (stripMap q) z (1, 0) +
        D.complexStructure.tangentEndomorphism (z.2, stripMap q z)
          (stripTimeDerivative D q z) = 0)
    (hds : MemLp (fun z ↦ fderiv ℝ (trineSpatialInclusion ∘ stripMap q) z (1, 0)) 2
      (volume.restrict Floer.openStrip)) :
    IntegrableOn (stripDensity D q) Floer.openStrip := by
  let qπ := TrineReindex.piMap q
  have hqπ := TrineReindex.piMap_smooth hq
  have hEqπ : ∀ z ∈ Floer.openStrip,
      mfderiv 𝓘(ℝ, Point) (sphereProductModel (Fin 3)) (stripMap qπ) z (1, 0) +
        (TrineReindex.piData D).complexStructure.tangentEndomorphism (z.2, stripMap qπ z)
          (stripTimeDerivative (TrineReindex.piData D) qπ z) = 0 := by
    intro z hz
    apply (TrineReindex.tupleMap_equation_iff D hqπ hz).1
    rw [TrineReindex.tupleMap_piMap]
    exact hEq z hz
  have hdsπ : MemLp (fun z ↦ fderiv ℝ
      (sphereProductInclusion (Fin 3) ∘ stripMap qπ) z (1, 0)) 2
      (volume.restrict Floer.openStrip) := hds
  have henergy := sphereProduct_stripFiniteEnergy_of_longitudinal_memLp
    (Fin 3) (TrineReindex.piData D) qπ hqπ hEqπ hdsπ
  refine henergy.congr_fun (fun z hz ↦ ?_)
    (isOpen_Ioo.preimage continuous_snd).measurableSet
  have h := TrineReindex.tupleMap_density D hqπ hz
  simpa only [TrineReindex.tupleMap_piMap] using h.symm

end JainFirst.Pairwise.TrineAmbient
