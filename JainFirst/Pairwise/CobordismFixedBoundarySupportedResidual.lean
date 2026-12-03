module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionOps
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructureFamily
public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all JainFirst.NativeInterface.V2.Strips

/-!
# The unfactored parameter residual on the original fixed-boundary tube

Only the ambient readout of the varying native structure changes. The
centre, compact tube, vertical inverse, and actual physical strip jets
are those of the given completed section. Its parameter residual is
not re-centered at the perturbed datum.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

namespace CobordismFixedBoundarySpatialSectionData

section Coefficients

variable {u₀ : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
  (B : ℝ → StripData form)

/-- Read the principal of the actual varying strip datum in the same chart. -/
def supportedPrincipal (q : ℝ × (Jets × E)) : E →L[ℝ] E :=
  cobordismFixedBoundary_principal T.smoothReadout
    (spatialAmbientStructure i C.normalize (B q.1).complexStructure) q.2

/-- Read the unfactored geometric residual of the actual varying datum. -/
def supportedZerothResidual (q : ℝ × (Jets × E)) : E :=
  cobordismFixedBoundary_zerothResidual T.smoothReadout
    (spatialAmbientStructure i C.normalize (B q.1).complexStructure) q.2

/-- Both coefficients retain the exact common ambient domain of the fixed
state chart, for the supplied jointly smooth real path. -/
theorem supportedCoefficients_smooth (hB : JointStripComplexSmooth (fun a ↦ (B a).complexStructure)) :
    ContDiffOn ℝ ∞ (C.supportedPrincipal B) (univ ×ˢ (C.U ×ˢ ball (0 : E) C.S.radius)) ∧
    ContDiffOn ℝ ∞ (C.supportedZerothResidual B) (univ ×ˢ (C.U ×ˢ ball (0 : E) C.S.radius)) := by
  let Λ := T.smoothReadout
  let D : Set (ℝ × (Jets × E)) := univ ×ˢ (C.U ×ˢ ball (0 : E) C.S.radius)
  let V (p : ℝ × (Jets × E)) := cobordismFixedBoundary_valueFeature p.2
  have hv : ContDiff ℝ ∞ V := contDiff_cobordismFixedBoundary_valueFeature.comp contDiff_snd
  have hD (p : ℝ × (Jets × E)) (hp : p ∈ D) := C.coefficientDomain hp.2
  have hR : ContDiffOn ℝ ∞ (cobordismFixedBoundary_globalReadout Λ ∘ V) D :=
    (contDiffOn_cobordismFixedBoundary_globalReadout T.readout_smooth).comp hv.contDiffOn
      (fun p hp ↦ (hD p hp).1)
  have hJ := contDiffOn_spatialAmbientStructure_family i C.normalize _ hB C.O_open
    i.contMDiff C.normalize_smooth
  let q (p : ℝ × (Jets × E)) : ℝ × (ℝ × W) := (p.1, cobordismFixedBoundary_timedValue Λ p.2)
  have hq : ContDiff ℝ ∞ q := contDiff_fst.prodMk
    ((contDiff_fst.fst.fst.comp contDiff_snd).prodMk (T.readout_smooth.comp hv))
  have hJ' := hJ.comp hq.contDiffOn
    (show MapsTo q D (univ ×ˢ (univ ×ˢ C.O)) from
      fun p hp ↦ ⟨mem_univ _, mem_univ _, (hD p hp).2⟩)
  have hV : ContDiff ℝ ∞ (fiberDerivative Λ ∘ V) :=
    (contDiff_cobordismFixedBoundary_fiberDerivative T.readout_smooth).comp hv
  have hH (v : Point) : ContDiff ℝ ∞ (fun p : ℝ × (Jets × E) ↦
      cobordismFixedBoundary_horizontal Λ p.2 v) :=
    (((contDiff_infty_iff_fderiv.1 T.readout_smooth).2.comp hv)).clm_apply
      (((contDiff_fst.snd.comp contDiff_snd).clm_apply contDiff_const).prodMk contDiff_const)
  exact ⟨hR.clm_comp (hJ'.clm_comp hV.contDiffOn),
    hR.clm_apply ((hH ds).contDiffOn.add (hJ'.clm_apply (hH dt).contDiffOn))⟩

/-- Exact reference readout on the same recorded coefficients, not merely
an agreement on the zero set. -/
theorem supportedZerothResidual_reference
    (hRef : ∀ q : ℝ × M, (B 0).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q)
    (p : Jets × E) : C.supportedZerothResidual B (0, p) = C.zerothResidual p := by
  rw [supportedZerothResidual, C.zerothResidual_eq]
  unfold cobordismFixedBoundary_zerothResidual spatialAmbientStructure
  rw [hRef]

end Coefficients

section Actual

variable {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output) {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

/-- With the literal zero Hamiltonian the centre coefficient is the
physical residual of the perturbed datum, read in the very same frame
that defines the completed state section. -/
theorem supportedZerothResidual_eq_physical (B : ℝ → StripData form) (a : ℝ)
    (hZero : ∀ t y, (B a).hamiltonian (t, y) = 0) {z : Point} (hz : z ∈ openStrip) :
    C.supportedZerothResidual B (a, C.background z, 0) =
      (F.frame (stripParameter z.1, chordParameter z.2)).symm (stripResidual (B a) u.map z) := by
  let Λ := T.smoothReadout
  let J := spatialAmbientStructure i C.normalize (B a).complexStructure
  let Q (w : Point) : Square := (stripParameter w.1, chordParameter w.2)
  let χ := cobordismFixedBoundary_physicalFeatures i u.map F.matrix
  let p : Jets × E := (C.background z, 0)
  let D : E →L[ℝ] W := mfderiv I 𝓘(ℝ, W) i (stripMap u.map z)
  have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hzN : closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz) (fun _ hy ↦ Ioo_subset_Icc_self hy)
  have hχ := contDiffOn_cobordismFixedBoundary_physicalFeatures i u.map F u.smooth
  have hχd := ((hχ z hzC).contDiffAt hzN).differentiableAt (by simp)
  have hΛ₀ (w : Point) : Λ (χ w, 0) = i (stripMap u.map w) := by
    have hc := (T.exact_readout (Q w) 0 (mem_ball_self T.radius_pos)).symm
    rw [T.center_eq] at hc
    exact hc
  have hD (v : Point) : cobordismFixedBoundary_horizontal Λ p v =
      D (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z v) := by
    have hdiff := (T.readout_smooth.differentiable (by simp) (χ z, 0)).hasFDerivAt.comp z
      (hχd.hasFDerivAt.prodMk (hasFDerivAt_const (0 : E) z))
    have hphys := mfderiv_comp_apply z (i.contMDiff.mdifferentiableAt (by simp))
      (((u.smooth z hzC).contMDiffAt hzN).mdifferentiableAt (by simp)) v
    rw [mfderiv_eq_fderiv] at hphys
    have heq : Λ ∘ (fun w : Point ↦ (χ w, (0 : E))) = i ∘ stripMap u.map := funext hΛ₀
    have hcomp : fderiv ℝ (i ∘ stripMap u.map) z =
        (fderiv ℝ Λ (χ z, 0)).comp ((fderiv ℝ χ z).prod 0) := by
      rw [← heq]
      exact hdiff.fderiv
    calc
      cobordismFixedBoundary_horizontal Λ p v = fderiv ℝ (i ∘ stripMap u.map) z v := by
        change cobordismFixedBoundary_horizontal Λ (C.background z, 0) v = _
        rw [C.background_exact z hzC, hcomp]
        change fderiv ℝ Λ (χ z, 0) (fderivWithin ℝ χ closedStrip z v, 0) = _
        rw [fderivWithin_of_mem_nhds hzN]
        rfl
      _ = D (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z v) := hphys
  have hJ (v : TangentSpace I (stripMap u.map z)) :
      J (z.2, i (stripMap u.map z)) (D v) =
        D ((B a).complexStructure.tangentEndomorphism (z.2, stripMap u.map z) v) :=
    spatialAmbientStructure_apply_inclusion i C.normalize (B a).complexStructure C.O_open i.contMDiff
      C.normalize_smooth (fun x _ ↦ C.ambientInclusion (mem_range_self x)) C.normalize_left z.2 _ v
  have ht : cobordismFixedBoundary_timedValue Λ p = (z.2, i (stripMap u.map z)) := by
    change cobordismFixedBoundary_timedValue Λ (C.background z, 0) = _
    rw [C.background_exact z hzC]
    exact Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one hzC)) (hΛ₀ z)
  have hV : cobordismFixedBoundary_valueFeature p =
      (cobordismFixedBoundaryFeature i u.map F.matrix (Q z), 0) := by
    change cobordismFixedBoundary_valueFeature (C.background z, (0 : E)) = _
    rw [C.background_exact z hzC]
    rfl
  have hdom : cobordismFixedBoundary_valueFeature p ∈ cobordismFixedBoundary_readoutDomain Λ :=
    (C.coefficientDomain (show p ∈ C.U ×ˢ ball (0 : E) C.S.radius from
      ⟨C.background_mem (subset_closure (mem_range_self z)), mem_ball_self C.S.radius_pos⟩)).1
  have hRead (v : TangentSpace I (stripMap u.map z)) :
      cobordismFixedBoundary_globalReadout Λ (cobordismFixedBoundary_valueFeature p) (D v) =
        (F.frame (Q z)).symm v := by
    have h := cobordismFixedBoundary_globalReadout_left hdom ((F.frame (Q z)).symm v)
    change cobordismFixedBoundary_globalReadout Λ (cobordismFixedBoundary_valueFeature p)
      (fiberDerivative Λ (cobordismFixedBoundary_valueFeature p) ((F.frame (Q z)).symm v)) = _ at h
    rw [hV, T.center_deriv, F.matrix_eq, ContinuousLinearEquiv.apply_symm_apply] at h
    rw [hV]
    exact h
  have hTime : stripTimeDerivative (B a) u.map z = mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z dt := by
    rw [stripTimeDerivative, show (fun x ↦ (B a).hamiltonian (z.2, x)) = fun _ ↦ 0 from
      funext (hZero z.2), SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero]
  change cobordismFixedBoundary_zerothResidual Λ J p = (F.frame (Q z)).symm (stripResidual (B a) u.map z)
  unfold cobordismFixedBoundary_zerothResidual stripResidual
  rw [hD ds, hD dt, ht, hJ]
  let x : E := mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds
  let y : E := (B a).complexStructure.tangentEndomorphism (z.2, stripMap u.map z)
    (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z dt)
  let y₀ : E := (B a).complexStructure.tangentEndomorphism (z.2, stripMap u.map z)
    (stripTimeDerivative (B a) u.map z)
  have hy : y₀ = y := congrArg (fun w : TangentSpace I (stripMap u.map z) ↦
    (show E from (B a).complexStructure.tangentEndomorphism (z.2, stripMap u.map z) w)) hTime
  let L : W →L[ℝ] E := cobordismFixedBoundary_globalReadout Λ (cobordismFixedBoundary_valueFeature p)
  let V : E →L[ℝ] E := (F.frame (Q z)).symm.toContinuousLinearMap
  change L (D x + D y) = V (x + y₀)
  calc
    L (D x + D y) = L (D (x + y)) := congrArg L (map_add D x y).symm
    _ = V (x + y) := hRead (x + y)
    _ = V (x + y₀) := congrArg (fun b : E ↦ V (x + b)) hy.symm

end Actual

end CobordismFixedBoundarySpatialSectionData

end JainFirst.Pairwise
