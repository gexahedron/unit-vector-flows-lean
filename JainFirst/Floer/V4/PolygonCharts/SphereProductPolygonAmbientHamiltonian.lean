module

public import JainFirst.Floer.V4.PolygonCharts.SphereProductAmbientSharp
public import JainFirst.Floer.Polygon
public import JainFirst.Floer.PolygonCalculus

/-! Each actual polygon Hamiltonian field has a smooth ambient expression
up to the unpunctured boundary. The derivative uses the original source
surface and differentiates the target slot. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable (D : Type) [Fintype D] {n : ℕ} (d : PolygonDomain n) {H : ℂ × (D → UnitSphere) → ℝ}

local notation "Raw" => (D → Vec3)
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Iᵣ" => 𝓘(ℝ,Raw)
local notation "A" => sphereProductAmbientOpen D
local notation "U" => Set.prod (PolygonDomain.surface d) (A : Set Raw)

private def extendHamiltonian (H : ℂ × Target → ℝ) (q : ℂ × Raw) : ℝ :=
  H (q.1,sphereProductNormalize D q.2)

/-- Ambient Hamiltonian vector obtained from the actual partially defined
source-target covector and the true symplectic inverse. -/
def sphereProductPolygonAmbientHamiltonian (H : ℂ × Target → ℝ) (q : ℂ × Raw) : Raw :=
  sphereProductAmbientSharp D q.2
    ((fderivWithin ℝ (extendHamiltonian D H) (U) q).comp (ContinuousLinearMap.inr ℝ ℂ Raw))

private theorem contDiffOn_extendHamiltonian
    (hH : ContMDiffOn (𝓘(ℝ,ℂ).prod Iₛ) 𝓘(ℝ) ∞ H (d.surface ×ˢ univ)) :
    ContDiffOn ℝ ∞ (extendHamiltonian D H) (U) := by
  have hSnd : MapsTo (Prod.snd : ℂ × Raw → Raw) (U) (A) := fun _ hq ↦ hq.2
  have hfst : ContMDiff 𝓘(ℝ,ℂ × Raw) 𝓘(ℝ,ℂ) ∞ (Prod.fst : ℂ × Raw → ℂ) := contDiff_fst.contMDiff
  have hsnd : ContMDiff 𝓘(ℝ,ℂ × Raw) Iᵣ ∞ (Prod.snd : ℂ × Raw → Raw) := contDiff_snd.contMDiff
  have hf : ContMDiffOn 𝓘(ℝ,ℂ × Raw) (𝓘(ℝ,ℂ).prod Iₛ) ∞
      (fun q : ℂ × Raw ↦ (q.1,sphereProductNormalize D q.2)) (U) :=
    hfst.contMDiffOn.prodMk ((contMDiffOn_sphereProductNormalize D).comp hsnd.contMDiffOn hSnd)
  exact (hH.comp hf (fun _ hq ↦ ⟨hq.1,mem_univ _⟩)).contDiffOn

theorem contDiffOn_sphereProductPolygonAmbientHamiltonian
    (hH : ContMDiffOn (𝓘(ℝ,ℂ).prod Iₛ) 𝓘(ℝ) ∞ H (d.surface ×ˢ univ)) :
    ContDiffOn ℝ ∞ (sphereProductPolygonAmbientHamiltonian D d H) (U) := by
  have hUD : UniqueDiffOn ℝ (U) := d.uniqueDiffOn_surface.prod (A).isOpen.uniqueDiffOn
  have hD : ContDiffOn ℝ ∞ (fun q ↦ (fderivWithin ℝ (extendHamiltonian D H) (U) q).comp
      (ContinuousLinearMap.inr ℝ ℂ Raw)) (U) :=
    ((contDiffOn_extendHamiltonian D d hH).fderivWithin hUD (by simp)).clm_comp contDiffOn_const
  have hSnd : MapsTo (Prod.snd : ℂ × Raw → Raw) (U) (A) := fun _ hq ↦ hq.2
  exact ((contDiffOn_sphereProductAmbientSharp D).comp contDiffOn_snd hSnd).clm_apply hD

theorem sphereProductPolygonAmbientHamiltonian_eq
    (hH : ContMDiffOn (𝓘(ℝ,ℂ).prod Iₛ) 𝓘(ℝ) ∞ H (d.surface ×ˢ univ))
    {w : ℂ} (hw : w ∈ d.surface) (x : Target) :
    sphereProductPolygonAmbientHamiltonian D d H (w,sphereProductInclusion D x) =
      mfderiv Iₛ Iᵣ (sphereProductInclusion D) x
        ((sphereProductForm D).hamiltonianVectorField (fun y ↦ H (w,y)) x) := by
  let y := sphereProductInclusion D x
  let f (v : Raw) := extendHamiltonian D H (w,v)
  have hy : y ∈ (A) := sphereProductInclusion_mem_ambientOpen D x
  have hU : (w,y) ∈ (U) := ⟨hw,hy⟩
  have hF := ((contDiffOn_extendHamiltonian D d hH).differentiableOn (by simp) (w,y) hU).hasFDerivWithinAt
  have hP : HasFDerivAt (fun v : Raw ↦ (w,v)) (ContinuousLinearMap.inr ℝ ℂ Raw) y :=
    (hasFDerivAt_const w y).prodMk (hasFDerivAt_id y)
  have hf := (hF.comp y hP.hasFDerivWithinAt
    (show MapsTo (fun v : Raw ↦ (w,v)) (A) (U) from fun _ h ↦ ⟨hw,h⟩)).hasFDerivAt
      ((A).isOpen.mem_nhds hy)
  have hN : sphereProductNormalize D y = x := sphereProductNormalize_inclusion D x
  have hny : sphereProductInclusion D (sphereProductNormalize D y) = y := congrArg (sphereProductInclusion D) hN
  have hDiff : DifferentiableAt ℝ f (sphereProductInclusion D (sphereProductNormalize D y)) :=
    hny.symm ▸ hf.differentiableAt
  have hField := sphereProductAmbientSharp_apply_fderiv D y f hDiff
  have hFn : f ∘ sphereProductInclusion D = fun k ↦ H (w,k) := by
    funext k
    change H (w,sphereProductNormalize D (sphereProductInclusion D k)) = _
    rw [sphereProductNormalize_inclusion]
  dsimp only at hField
  have hDarg := congrArg (fderiv ℝ f) hny
  rw [hDarg,hFn] at hField
  have hDf : fderiv ℝ f y =
      (fderivWithin ℝ (extendHamiltonian D H) (U) (w,y)).comp (ContinuousLinearMap.inr ℝ ℂ Raw) := hf.fderiv
  change sphereProductAmbientSharp D y
    ((fderivWithin ℝ (extendHamiltonian D H) (U) (w,y)).comp (ContinuousLinearMap.inr ℝ ℂ Raw)) = _
  rw [← hDf]
  exact hField.trans (congrArg (fun s : Target ↦
    (mfderiv Iₛ Iᵣ (sphereProductInclusion D) s
      ((sphereProductForm D).hamiltonianVectorField (fun k ↦ H (w,k)) s) : Raw)) hN)

end JainFirst.Floer.V4
