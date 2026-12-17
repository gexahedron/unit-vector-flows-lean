module

public import JainFirst.Analysis.StripExponentialLp
public import JainFirst.Pairwise.TrineSpatialSectionBackground
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Native.BlockF2TraceBound

/-! Square integrability of the actual trine chart's longitudinal feature.
The time component is constant in the longitudinal direction. The remaining
components inherit the reference strip's certified first-jet decay. -/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 TrineReindex JainFirst.Analysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "side" b => (ite (b = true) chordFinish chordStart)

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))

local notation "K" => trineSpatialIndexedMap u.map
local notation "feature" => trineSpatialResidualFeatureMap u.map T
local notation "raw" => (fun w : Point ↦ fun i : Fin 3 ↦ ofLp (stripMap K w i : Vec3))
local notation "rotation" => stripMap T.matrixMap

/-- The actual finite-strip feature takes values in its compactified image. -/
theorem trineSpatialResidualFeatureMap_range_subset :
    range feature ⊆ range (trineSpatialFeatures u.map T) := by
  rintro _ ⟨w, rfl⟩
  exact ⟨(stripParameter w.1, chordParameter w.2), rfl⟩

/-- The time slot contributes zero to the actual longitudinal derivative. -/
theorem trineSpatialResidualFeatureMap_fderivWithin_longitudinal {w : Point}
    (hw : w ∈ Floer.closedStrip) :
    fderivWithin ℝ feature Floer.closedStrip w (1, 0) =
      (0, fderivWithin ℝ raw Floer.closedStrip w (1, 0),
        fderivWithin ℝ rotation Floer.closedStrip w (1, 0)) := by
  have hR : ContDiffOn ℝ ∞ raw Floer.closedStrip := by
    apply contDiffOn_pi.2
    intro i
    have hi : ContMDiff Iπ (𝓡 2) ∞ (fun q : Fin 3 → UnitSphere ↦ q i) :=
      contMDiff_apply (i := i)
    exact ((contMDiff_unitSphere_raw.comp (hi.comp contMDiff_toPi)).comp_contMDiffOn u.smooth).contDiffOn
  have hM : ContDiffOn ℝ ∞ rotation Floer.closedStrip := T.matrixMap_smooth
  have hEq : EqOn feature (fun z : Point ↦ (z.2, raw z, rotation z)) Floer.closedStrip := by
    intro z hz
    exact Prod.ext (trineSpatialResidualFeatureMap_time u.map T hz) rfl
  have hD : fderivWithin ℝ feature Floer.closedStrip w =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((fderivWithin ℝ raw Floer.closedStrip w).prod (fderivWithin ℝ rotation Floer.closedStrip w)) := by
    rw [fderivWithin_congr' hEq hw]
    exact (hasFDerivAt_snd.hasFDerivWithinAt.prodMk
      (((hR.differentiableOn (by simp)) w hw).hasFDerivWithinAt.prodMk
        ((hM.differentiableOn (by simp)) w hw).hasFDerivWithinAt)).fderivWithin
          (uniqueDiffOn_closedStrip w hw)
  exact DFunLike.congr_fun hD (1, 0)

/-- The actual reference end estimate controls the longitudinal derivative
with the same positive exponential rate. -/
theorem exists_trineSpatialFeature_longitudinal_decay
    (hCert : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate K i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (out : Bool) {a : TrineProduct} (ha : ∀ t, (if out then output else input).val t = a) :
    ∃ B > (0 : ℝ), ∀ᶠ s in tail (!out), ∀ t ∈ Width,
      ‖fderivWithin ℝ feature Floer.closedStrip (s, t) (1, 0)‖ ≤ B * Real.exp (-γ * |s|) := by
  obtain ⟨_, B, hB, hTail⟩ := exists_trineSpatialFeature_end_C1 u T hCert hγ hDecay out ha
  refine ⟨B, hB, ?_⟩
  filter_upwards [hTail] with s hs
  intro t ht
  let z : Point := (s, t)
  let A := fderivWithin ℝ raw Floer.closedStrip z
  let J := fderivWithin ℝ rotation Floer.closedStrip z
  let e : Point := (1, 0)
  have he : ‖e‖ = 1 := by simp [e, Prod.norm_def]
  have hA : ‖A e‖ ≤ ‖A‖ := by simpa only [he, mul_one] using A.le_opNorm e
  have hJ : ‖J e‖ ≤ ‖J‖ := by simpa only [he, mul_one] using J.le_opNorm e
  have hAJ : ‖A‖ + ‖J‖ ≤ B * Real.exp (-γ * |s|) := by
    have h := hs t ht
    change ‖raw z - (fun i ↦ ofLp (toPi a i : Vec3))‖ + ‖A‖ +
      ‖rotation z - T.matrixMap (side (!out), stripTransportMidpoint)‖ + ‖J‖ ≤ _ at h
    linarith only [h, norm_nonneg (raw z - (fun i ↦ ofLp (toPi a i : Vec3))),
      norm_nonneg (rotation z - T.matrixMap (side (!out), stripTransportMidpoint))]
  change ‖fderivWithin ℝ feature Floer.closedStrip z e‖ ≤ _
  rw [trineSpatialResidualFeatureMap_fderivWithin_longitudinal u T ht]
  have hnorm : ‖((0 : ℝ), A e, J e)‖ ≤ ‖A‖ + ‖J‖ := by
    simp only [Prod.norm_def, norm_zero]
    exact max_le (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (max_le (hA.trans (le_add_of_nonneg_right (norm_nonneg J)))
        (hJ.trans (le_add_of_nonneg_left (norm_nonneg A))))
  exact hnorm.trans hAJ

/-- Certified reference tails imply longitudinal square integrability on
the entire physical strip. No condition on a displaced state is used. -/
theorem memLp_trineSpatialFeature_longitudinal_two
    (hCert : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate K i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (a : Bool → TrineProduct)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out) :
    MemLp (fun w ↦ fderivWithin ℝ feature Floer.closedStrip w (1, 0)) 2
      (volume.restrict Floer.openStrip) := by
  let f : Point → TrineSpatialFeatures := fun w ↦ fderivWithin ℝ feature Floer.closedStrip w (1, 0)
  have hTail (positive : Bool) :
      ∃ B > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
        ‖f (s, t)‖ ≤ B * Real.exp (-γ * |s|) := by
    simpa only [Bool.not_not] using
      exists_trineSpatialFeature_longitudinal_decay u T hCert hγ hDecay (!positive) (ha (!positive))
  obtain ⟨cL, _, hL⟩ := hTail false
  obtain ⟨cR, _, hR⟩ := hTail true
  obtain ⟨sL, hL⟩ := eventually_atBot.1 hL
  obtain ⟨sR, hR⟩ := eventually_atTop.1 hR
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ feature Floer.closedStrip) Floer.closedStrip :=
    ((contDiffOn_infty_iff_fderivWithin uniqueDiffOn_closedStrip).1
      (contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth)).2
  have hf : ContinuousOn f Floer.closedStrip :=
    (hD.clm_apply (contDiffOn_const (c := (1, 0)))).continuousOn
  refine memLp_strip_of_exp_decay hf hγ (C := max cL cR) (R := max (-sL) sR) ?_ 2
  intro w hw hlarge
  rcases le_or_gt 0 w.1 with hs | hs
  · have hs' : sR ≤ w.1 := (le_max_right _ _).trans ((abs_of_nonneg hs) ▸ hlarge)
    simpa only [neg_mul] using (hR w.1 hs' w.2 hw).trans
      (mul_le_mul_of_nonneg_right (le_max_right cL cR) (Real.exp_pos _).le)
  · have hs' : w.1 ≤ sL := by
      rw [abs_of_neg hs] at hlarge
      linarith only [hlarge, le_max_left (-sL) sR]
    simpa only [neg_mul] using (hL w.1 hs' w.2 hw).trans
      (mul_le_mul_of_nonneg_right (le_max_left cL cR) (Real.exp_pos _).le)

end JainFirst.Pairwise.TrineAmbient
