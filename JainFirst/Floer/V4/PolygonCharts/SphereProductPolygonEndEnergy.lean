module

public import JainFirst.Floer.V4.PolygonCharts.ConformalEndIntegrability
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndFlowEquation
public import JainFirst.Floer.V4.PolygonCharts.SphereProductPolygonCompactEnergy
public import JainFirst.NativeInterface.Data
import all JainFirst.Floer.V4.PairExistence.SphereProductAmbientStripEnergy
import all JainFirst.Floer.Cards.ClassInvariantEnds
import Mathlib.MeasureTheory.Function.L2Space

/-! The actual polygon equation controls energy by its longitudinal
ambient derivative in each prescribed conformal end. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.V4

open NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable (D : Type) [Fintype D] {O : Type} {L : O → Set (D → UnitSphere)}
  (F : FloerGeometry (form := sphereProductForm D) L) (hF : F.MatchesEnds)
  {n : ℕ} (X : Fin (n+1) → O) (d : PolygonDomain n)
  (u : ℂ → D → UnitSphere)
  (hu : ContMDiffOn 𝓘(ℝ,ℂ) (sphereProductModel D) ∞ u d.surface)
  (hEq : PerturbedCR (F.polygonData n X d) u)

local notation "P" => (D → UnitSphere)
local notation "Raw" => (D → Vec3)
local notation "Iₛ" => sphereProductModel D
local notation "Iᵣ" => 𝓘(ℝ,Raw)
local notation "Point" => (ℝ × ℝ)
local notation "I₀" => 𝓘(ℝ,Point)
local notation "σ" => sphereProductForm D
local notation "ι" => sphereProductInclusion D
local notation "dι" => mfderiv Iₛ Iᵣ (sphereProductInclusion D)
local notation "Q" => FloerGeometry.polygonData F n X d

include hF hu hEq

theorem integrableOn_sphereProductPolygon_end_energy_of_longitudinal (i : Fin (n+1))
    (hL2 : MemLp (fun q : Point ↦ fderiv ℝ ((ι) ∘ u ∘ ((Q).endChart i).toFun) q (1,0)) 2
      ((volume : Measure Point).restrict (interior (endHalfStrip (decide (i = 0)))))) :
    let e := ((Q).endChart i).toFun
    IntegrableOn (fun q : Point ↦ (σ).eval₂ (u (e q))
      ((Q).derivative u (e q) (fderiv ℝ e q (1,0)))
      ((Q).derivative u (e q) (fderiv ℝ e q (0,1))))
      (interior (endHalfStrip (decide (i = 0)))) := by
  let a := (Q).endChart i
  let T := F.stripDataAtEnd X i
  let e := a.toFun
  let U := interior (endHalfStrip (decide (i = 0)))
  let v := u ∘ e
  let w := (ι) ∘ v
  let x (q : Point) := fderiv ℝ w q (1,0)
  let J (q : Point) := roundSpatialAmbientStructure D T.complexStructure (q.2,w q)
  let E (q : Point) := sphereProductAmbientEval₂ D (w q) (x q) (J q (x q))
  have hv : ContMDiffOn I₀ Iₛ ∞ v U :=
    hu.comp (a.smooth.mono interior_subset).contMDiffOn (fun _ hq ↦ a.mapsTo_surface (interior_subset hq))
  have hw : ContDiffOn ℝ ∞ w U := ((sphereProductInclusion_contMDiff D).comp_contMDiffOn hv).contDiffOn
  have hx := (hw.continuousOn_fderiv_of_isOpen isOpen_interior (by simp)).clm_apply
    (continuousOn_const (c := ((1,0) : Point)))
  have hJ : ContinuousOn J U := (contDiffOn_roundSpatialAmbientStructure D T.complexStructure).continuousOn.comp
    (continuousOn_snd.prodMk hw.continuousOn) (fun q _ ↦ ⟨mem_univ _,sphereProductInclusion_mem_ambientOpen D (v q)⟩)
  have hE : ContinuousOn E U := (continuous_sphereProductAmbientEval₂ D).comp_continuousOn
    (hw.continuousOn.prodMk (hx.prodMk (hJ.clm_apply hx)))
  obtain ⟨B,hB,hBound⟩ := exists_roundSpatialAmbientStructure_norm_bound D T
  have hI : IntegrableOn E U := by
    have hSq : IntegrableOn (fun q ↦ ‖x q‖ ^ 2) U := hL2.integrable_norm_pow two_ne_zero
    apply (hSq.const_mul ((Fintype.card D : ℝ) * B)).mono'
      (hE.aestronglyMeasurable isOpen_interior.measurableSet)
    filter_upwards [ae_restrict_mem (show MeasurableSet U from isOpen_interior.measurableSet)] with q hq
    have ht : q.2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ((mem_interior_endHalfStrip_iff _ _).1 hq).2
    have hN : ‖J q (x q)‖ ≤ B * ‖x q‖ := ((J q).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hBound q.2 ht (v q)) (norm_nonneg _))
    calc
      ‖E q‖ ≤ (Fintype.card D : ℝ) * ‖x q‖ * ‖J q (x q)‖ :=
        abs_sphereProductAmbientEval₂_inclusion_le D (v q) _ _
      _ ≤ (Fintype.card D : ℝ) * ‖x q‖ * (B * ‖x q‖) := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = (Fintype.card D : ℝ) * B * ‖x q‖ ^ 2 := by ring
  refine hI.congr_fun (fun q hq ↦ ?_) isOpen_interior.measurableSet
  have hJq : (Q).residualAlong u (e q) (fderiv ℝ e q (1,0)) = 0 := by
    rw [PolygonData.residualAlong_eq_crDirectionChange,PolygonData.residualAlong_one,
      hEq _ (a.mapsTo_interior _ hq),sub_self,map_zero]
  rw [F.residualAlong_endChart_eq hF X d u hu i hq,sub_eq_zero] at hJq
  have hd : MDifferentiableAt I₀ Iₛ v q := (hv.contMDiffAt (isOpen_interior.mem_nhds hq)).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt Iₛ Iᵣ (ι) (v q) := (sphereProductInclusion_contMDiff D).mdifferentiableAt (by simp)
  have hD := mfderiv_comp q hi hd
  rw [mfderiv_eq_fderiv] at hD
  have hS : x q = (dι) (v q) (mfderiv I₀ Iₛ v q (1,0)) := DFunLike.congr_fun hD (1,0)
  change E q = (σ).eval₂ (v q)
    ((Q).derivative u (e q) (fderiv ℝ e q (1,0))) ((Q).derivative u (e q) (fderiv ℝ e q (0,1)))
  rw [F.derivative_endChart_eq hF X d u hu i hq (1,0),F.derivative_endChart_eq hF X d u hu i hq (0,1)]
  simp only [zero_smul,one_smul,sub_zero]
  rw [hJq,sphereProductForm_eval₂_eq_ambientEval₂]
  unfold E
  rw [hS]
  exact congrArg (sphereProductAmbientEval₂ D (w q) ((dι) (v q) (mfderiv I₀ Iₛ v q (1,0))))
    (roundSpatialAmbientStructure_apply_inclusion D T.complexStructure q.2 (v q) _)

theorem integrableOn_sphereProductPolygon_energy_of_end_longitudinal
    (hL2 : ∀ i : Fin (n+1), let e := ((Q).endChart i).toFun
      MemLp (fun q : Point ↦ fderiv ℝ ((ι) ∘ u ∘ e) q (1,0)) 2
        ((volume : Measure Point).restrict (interior (endHalfStrip (decide (i = 0)))))) :
    IntegrableOn ((Q).energyDensity u) openDisc :=
  (Q).integrableEnergy_of_core_and_ends u
    (fun _ hK hKd ↦ integrableOn_sphereProductPolygon_energy_compact D (Q) hu hK hKd)
    (fun i ↦ integrableOn_sphereProductPolygon_end_energy_of_longitudinal D F hF X d u hu hEq i (hL2 i))

end JainFirst.Floer.V4
