module

public import JainFirst.Floer.V4.PolygonCharts.SphereProductPolygonAmbientHamiltonian
public import JainFirst.Floer.V4.PairExistence.SphereProductAmbientStripEnergy
public import JainFirst.DiscBoundaryExpansionEmbedding
import all JainFirst.Floer.Polygon

/-! On a compact part of the unpunctured source, smoothness up to each
side gives integrability of the original sphere-product energy density. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable (D : Type) [Fintype D] {n : ℕ} {d : PolygonDomain n}

local notation "P" => (D → UnitSphere)
local notation "Raw" => (D → Vec3)
local notation "Iₛ" => sphereProductModel D
local notation "Iᵣ" => 𝓘(ℝ,Raw)
local notation "σ" => sphereProductForm D
local notation "ι" => sphereProductInclusion D
local notation "dι" => mfderiv Iₛ Iᵣ (sphereProductInclusion D)

theorem integrableOn_sphereProductPolygon_energy_compact
    (Q : PolygonData d (σ)) {u : ℂ → P} (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d.surface)
    {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ d.surface) :
    IntegrableOn (Q.energyDensity u) (K ∩ openDisc) := by
  let v := (ι) ∘ u
  let H₁ := sphereProductPolygonAmbientHamiltonian D d (fun q : ℂ × P ↦ Q.hamiltonianReal q.1 q.2)
  let H₂ := sphereProductPolygonAmbientHamiltonian D d (fun q : ℂ × P ↦ Q.hamiltonianImag q.1 q.2)
  let a (w : ℂ) := fderivWithin ℝ v d.surface w 1 - H₁ (w,v w)
  let b (w : ℂ) := fderivWithin ℝ v d.surface w Complex.I - H₂ (w,v w)
  let g (w : ℂ) := sphereProductAmbientEval₂ D (v w) (a w) (b w)
  have hv : ContDiffOn ℝ ∞ v d.surface := ((sphereProductInclusion_contMDiff D).comp_contMDiffOn hu).contDiffOn
  have hDv := hv.continuousOn_fderivWithin d.uniqueDiffOn_surface (by simp)
  have hMap : MapsTo (fun w ↦ (w,v w)) d.surface (d.surface ×ˢ (sphereProductAmbientOpen D : Set Raw)) :=
    fun w hw ↦ ⟨hw,sphereProductInclusion_mem_ambientOpen D (u w)⟩
  have hq : ContinuousOn (fun w ↦ (w,v w)) d.surface := continuousOn_id.prodMk hv.continuousOn
  have hHa := (contDiffOn_sphereProductPolygonAmbientHamiltonian D d Q.smoothReal).continuousOn.comp hq hMap
  have hHb := (contDiffOn_sphereProductPolygonAmbientHamiltonian D d Q.smoothImag).continuousOn.comp hq hMap
  have ha : ContinuousOn a d.surface := (hDv.clm_apply continuousOn_const).sub hHa
  have hb : ContinuousOn b d.surface := (hDv.clm_apply continuousOn_const).sub hHb
  have hg : ContinuousOn g d.surface := (continuous_sphereProductAmbientEval₂ D).comp_continuousOn
    (hv.continuousOn.prodMk (ha.prodMk hb))
  refine ((hg.mono hKd).integrableOn_compact hK).mono_set inter_subset_left |>.congr_fun ?_
    (hK.isClosed.measurableSet.inter isOpen_ball.measurableSet)
  intro w hw
  have hwd := hKd hw.1
  have hN : d.surface ∈ 𝓝 w := mem_of_superset (isOpen_ball.mem_nhds hw.2)
    (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hd := (hu.contMDiffAt hN).mdifferentiableAt (by simp)
  have hI : MDifferentiableAt Iₛ Iᵣ (ι) (u w) :=
    (sphereProductInclusion_contMDiff D).mdifferentiableAt (by simp)
  have hdv := mfderiv_comp w hI hd
  rw [mfderiv_eq_fderiv] at hdv
  have hD (r : ℂ) : fderivWithin ℝ v d.surface w r =
      (dι) (u w) (mfderiv 𝓘(ℝ,ℂ) Iₛ u w r) := by
    rw [fderivWithin_of_mem_nhds hN]
    exact DFunLike.congr_fun hdv r
  have hA : H₁ (w,v w) = (dι) (u w) ((σ).hamiltonianVectorField (Q.hamiltonianReal w) (u w)) :=
    sphereProductPolygonAmbientHamiltonian_eq D d Q.smoothReal hwd (u w)
  have hB : H₂ (w,v w) = (dι) (u w) ((σ).hamiltonianVectorField (Q.hamiltonianImag w) (u w)) :=
    sphereProductPolygonAmbientHamiltonian_eq D d Q.smoothImag hwd (u w)
  have hA' : a w = (dι) (u w) (Q.derivative u w 1) := by
    unfold a PolygonData.derivative
    simp only [one_re,one_im,one_smul,zero_smul,sub_zero,map_sub,hD,hA]
  have hB' : b w = (dι) (u w) (Q.derivative u w Complex.I) := by
    unfold b PolygonData.derivative
    simp only [I_re,I_im,one_smul,zero_smul,sub_zero,map_sub,hD,hB]
  change sphereProductAmbientEval₂ D ((ι) (u w)) (a w) (b w) = _
  rw [hA',hB']
  exact (sphereProductForm_eval₂_eq_ambientEval₂ D (u w) _ _).symm

end JainFirst.Floer.V4
