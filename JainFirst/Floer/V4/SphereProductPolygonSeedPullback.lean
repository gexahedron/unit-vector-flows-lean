module

public import JainFirst.Floer.PolygonBlockSeedActions
public import JainFirst.Floer.PolygonBlockSeedSourceFeatures
public import JainFirst.Floer.V4.PolygonCharts.SphereProductAmbientSharp

import all JainFirst.Floer.PolygonBlockSeedActions
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! The weighted seed action factors through the derivative of the actual
ambient normalization map into the compactified source and sphere product. -/

open Complex Function Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

public noncomputable section

namespace JainFirst.Floer.V4

open NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2100000

variable (D : Type) [Fintype D]

local notation "Raw" => (D → Vec3)
local notation "M" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "I₁" => (ModelWithCorners.prod 𝓘(ℝ,ℂ) Iₛ)
local notation "Iᵣ" => 𝓘(ℝ, Raw)
local notation "F" => (ℂ →L[ℝ] ℝ)
local notation "V" => (ℂ × Raw)
local notation "Fder" => (V →L[ℝ] F)
local notation "Field" => C^∞⟮I₁, OnePoint ℂ × M; 𝓘(ℝ,F), F⟯
local notation "U" => (Prod.snd ⁻¹' (sphereProductAmbientOpen D : Set Raw))
local notation "σ" => sphereProductForm D

/-- The finite normalized source coordinate and the actual native radial
target normalization give a smooth compactified seed feature. -/
def sphereProductSeedFeature (q : V) : OnePoint ℂ × M :=
  ((q.1 : OnePoint ℂ),sphereProductNormalize D q.2)

theorem isOpen_sphereProductSeedFeatureSource : IsOpen (U : Set V) :=
  (sphereProductAmbientOpen D).isOpen.preimage continuous_snd

theorem sphereProductSeedFeature_contMDiffOn :
    ContMDiffOn 𝓘(ℝ,V) I₁ ∞ (sphereProductSeedFeature D) U := by
  have hf : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℂ) ∞ (Prod.fst : V → ℂ) := contDiff_fst.contMDiff
  have hs : ContMDiff 𝓘(ℝ,V) Iᵣ ∞ (Prod.snd : V → Raw) := contDiff_snd.contMDiff
  exact (contMDiff_onePoint_complex_coe.comp_contMDiffOn hf.contMDiffOn).prodMk
    ((contMDiffOn_sphereProductNormalize D).comp hs.contMDiffOn (fun _ h ↦ h))

private def sphereProductSeedAmbientPullback (w : Raw) (a : ℂ) : Fder →L[ℝ] Raw :=
  let restrictRaw := (ContinuousLinearMap.compL ℝ Raw V F).flip (ContinuousLinearMap.inr ℝ ℂ Raw)
  let ev := ContinuousLinearMap.compL ℝ Raw F ℝ (ContinuousLinearMap.apply ℝ ℝ a)
  (sphereProductAmbientSharp D w).comp (ev.comp restrictRaw)

private theorem sphereProductSeedAmbientPullback_continuousOn
    {w : ℂ → Raw} {a : ℂ → ℂ} {K : Set ℂ}
    (hw : ContinuousOn w K) (hwU : MapsTo w K (sphereProductAmbientOpen D : Set Raw))
    (ha : ContinuousOn a K) :
    ContinuousOn (fun z ↦ sphereProductSeedAmbientPullback D (w z) (a z)) K := by
  let restrictRaw := (ContinuousLinearMap.compL ℝ Raw V F).flip (ContinuousLinearMap.inr ℝ ℂ Raw)
  let ev : ℂ →L[ℝ] F →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  have hS := ((contDiffOn_sphereProductAmbientSharp D).continuousOn.comp hw hwU)
  have hA := ((ContinuousLinearMap.compL ℝ Raw F ℝ).continuous.comp ev.continuous).comp_continuousOn ha
  exact hS.clm_comp (hA.clm_comp (continuousOn_const (c := restrictRaw)))

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The exact physical first-derivative coefficient in the two residual
slots, followed by the fixed-state frame including its cylindrical weight. -/
def sphereProductSeedLinearCoefficient
    (w : Raw) (a b : ℂ) (J : Raw →L[ℝ] Raw) (R : Raw →L[ℝ] B) : Fder →L[ℝ] B :=
  R.comp (J.comp (sphereProductSeedAmbientPullback D w a) - sphereProductSeedAmbientPullback D w b)

theorem sphereProductSeedLinearCoefficient_continuousOn
    {w : ℂ → Raw} {a b : ℂ → ℂ} {J : ℂ → Raw →L[ℝ] Raw} {R : ℂ → Raw →L[ℝ] B} {K : Set ℂ}
    (hw : ContinuousOn w K) (hwU : MapsTo w K (sphereProductAmbientOpen D : Set Raw))
    (ha : ContinuousOn a K) (hb : ContinuousOn b K) (hJ : ContinuousOn J K) (hR : ContinuousOn R K) :
    ContinuousOn (fun z ↦ sphereProductSeedLinearCoefficient D (w z) (a z) (b z) (J z) (R z)) K :=
  hR.clm_comp ((hJ.clm_comp (sphereProductSeedAmbientPullback_continuousOn D hw hwU ha)).sub
    (sphereProductSeedAmbientPullback_continuousOn D hw hwU hb))

private theorem sphereProductSeedAmbientPullback_eq (f : Field) (ζ a : ℂ) (x : M) :
    let w := sphereProductInclusion D x
    let j := fderiv ℝ (f ∘ sphereProductSeedFeature D) (ζ,w)
    sphereProductSeedAmbientPullback D w a j =
      mfderiv Iₛ Iᵣ (sphereProductInclusion D) x
        ((σ).hamiltonianVectorField (fun y ↦ f ((ζ : OnePoint ℂ),y) a) x) := by
  let w := sphereProductInclusion D x
  let g := f ∘ sphereProductSeedFeature D
  let h (y : Raw) : ℝ := g (ζ,y) a
  have hw := sphereProductInclusion_mem_ambientOpen D x
  have hg : DifferentiableAt ℝ g (ζ,w) :=
    (((f.contMDiff.comp_contMDiffOn (sphereProductSeedFeature_contMDiffOn D)) (ζ,w) hw).contMDiffAt
      ((isOpen_sphereProductSeedFeatureSource D).mem_nhds hw)).contDiffAt.differentiableAt (by simp)
  have hInr : HasFDerivAt (fun y : Raw ↦ (ζ,y)) (ContinuousLinearMap.inr ℝ ℂ Raw) w :=
    (hasFDerivAt_const ζ w).prodMk (hasFDerivAt_id w)
  have hDiff := (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp w (hg.hasFDerivAt.comp w hInr)
  have hFun : h ∘ sphereProductInclusion D = fun y ↦ f ((ζ : OnePoint ℂ),y) a := by
    funext y
    simp only [h,g,comp_apply,sphereProductSeedFeature,sphereProductNormalize_inclusion]
  have hPoint : sphereProductNormalize D w = x := sphereProductNormalize_inclusion D x
  have hDer :
      fderiv ℝ h w = (ContinuousLinearMap.apply ℝ ℝ a).comp
        ((fderiv ℝ g (ζ,w)).comp (ContinuousLinearMap.inr ℝ ℂ Raw)) := hDiff.fderiv
  have hSharp := sphereProductAmbientSharp_apply_fderiv D w h (by rw [hPoint]; exact hDiff.differentiableAt)
  dsimp only at hSharp
  rw [hPoint,hFun,hDer] at hSharp
  change sphereProductSeedAmbientPullback D w a (fderiv ℝ g (ζ,w)) = _
  simpa only [sphereProductSeedAmbientPullback,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply,ContinuousLinearMap.flip_apply] using hSharp

/-- The literal full seed action on the original punctured surface
equals the compactified feature derivative, with both actual slots. -/
theorem polygonBlockSeedAction_eq_sphereProductSeedCoefficient
    {n : ℕ} (d : PolygonDomain n) (hn : 2 ≤ n) (S : SobolevData)
    (Q : PolygonData d σ) (u : ℂ → M)
    (frame : ∀ z, TangentSpace Iₛ (u z) ≃L[ℝ] B)
    (f : Field) (z : ℂ) (J : Raw →L[ℝ] Raw) (R : Raw →L[ℝ] B)
    (hJ : ∀ v : TangentSpace Iₛ (u z), J (mfderiv Iₛ Iᵣ (sphereProductInclusion D) (u z) v) =
      mfderiv Iₛ Iᵣ (sphereProductInclusion D) (u z) (Q.complexStructure z (u z) v))
    (hR : ∀ v : TangentSpace Iₛ (u z), R (mfderiv Iₛ Iᵣ (sphereProductInclusion D) (u z) v) = frame z v) :
    polygonBlockSeedAction d S Q u frame f z =
      sphereProductSeedLinearCoefficient D (sphereProductInclusion D (u z))
        (polygonBlockSeedDirection d hn S.first z)
        (polygonBlockSeedDirection d hn (fun z ↦ Complex.I * S.first z) z) J R
        (fderiv ℝ (f ∘ sphereProductSeedFeature D)
          (polygonBlockSeedCoordinate d hn z,sphereProductInclusion D (u z))) := by
  let ζ := polygonBlockSeedCoordinate d hn z
  let a := polygonBlockSeedDirection d hn S.first z
  let b := polygonBlockSeedDirection d hn (fun z ↦ Complex.I * S.first z) z
  let η (v : ℂ) (x : M) := f ((v : OnePoint ℂ),x)
  have h₀ : (fun x ↦ blockSeedHamiltonian n η d z x (S.first z)) = fun x ↦ f ((ζ : OnePoint ℂ),x) a :=
    funext fun x ↦ blockSeedHamiltonian_eq_sourceFeatures d hn η S.first z x
  have h₁ : (fun x ↦ blockSeedHamiltonian n η d z x (Complex.I * S.first z)) = fun x ↦ f ((ζ : OnePoint ℂ),x) b :=
    funext fun x ↦ blockSeedHamiltonian_eq_sourceFeatures d hn η (fun z ↦ Complex.I * S.first z) z x
  let w := sphereProductInclusion D (u z)
  let j := fderiv ℝ (f ∘ sphereProductSeedFeature D) (ζ,w)
  unfold polygonBlockSeedAction
  change frame z (Q.complexStructure z (u z) ((σ).hamiltonianVectorField _ (u z)) -
      (σ).hamiltonianVectorField _ (u z)) =
    R (J (sphereProductSeedAmbientPullback D w a j) - sphereProductSeedAmbientPullback D w b j)
  rw [h₀,h₁,sphereProductSeedAmbientPullback_eq,sphereProductSeedAmbientPullback_eq,hJ]
  let dI : TangentSpace Iₛ (u z) →L[ℝ] Raw := mfderiv Iₛ Iᵣ (sphereProductInclusion D) (u z)
  let v₀ : TangentSpace Iₛ (u z) := Q.complexStructure z (u z)
    ((σ).hamiltonianVectorField (fun y ↦ f ((ζ : OnePoint ℂ),y) a) (u z))
  let v₁ : TangentSpace Iₛ (u z) :=
    (σ).hamiltonianVectorField (fun y ↦ f ((ζ : OnePoint ℂ),y) b) (u z)
  change frame z (v₀-v₁) = R (dI v₀ - dI v₁)
  exact (hR (v₀-v₁)).symm.trans (congrArg R (dI.map_sub v₀ v₁))

end JainFirst.Floer.V4

