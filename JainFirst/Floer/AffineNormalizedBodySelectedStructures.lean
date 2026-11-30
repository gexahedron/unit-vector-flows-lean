module

public import JainFirst.Floer.AffineBodySelectedStructures
public import JainFirst.Floer.AffineBodyNormalizerInverse
import all JainFirst.Floer.AffineBodySelectedStructures
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.Floer.AffineMovingSewingCompression
import all JainFirst.Floer.AffineSewingCompression
import all JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.StableNormalization

/-! Selected structures on the normalized moving affine parent. -/

public noncomputable section

open Bundle Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  (T : DomainTree O) (hT : T.Valid) (R : T.AffineBodyRadii hT)
  (P : O × O → StripData form) (h₀ : form.Compatible J₀)

local notation "Body" => Fin T.bodyCount → ℝ
local notation "B" => SewingParameters T.edges T.bodyCount
local notation "Q" => T.affineBodyCompressedParametersWith hT R
local notation "d" => T.bodyDomains hT
local notation "Tᵦ" => (fun p : B ↦ T.withComponentDomains (T.bodyDomains hT (Prod.snd p)))
local notation "hᵦ" => (fun p : B ↦ withComponentDomains_valid hT (T.bodyDomains hT (Prod.snd p)))
local notation "Target" => (I.prod 𝓘(ℝ, E →L[ℝ] E))
local notation "Endo" => (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)

variable (D : ∀ (u : Fin T.bodyCount → ℝ) (v : Fin (T.edges + 1)), PolygonData (T.bodyDomains hT u v) form)
  (hInput : ∀ (v : Fin (T.edges + 1)) (j : Fin (T.arity v)), ContDiff ℝ ∞ (fun u ↦ (R u v).input j))
  (hOutput : ∀ v : Fin (T.edges + 1), ContDiff ℝ ∞ (fun u ↦ (R u v).output))
  (hPlateau : ∀ u v, (R u v).StructurePlateaus (D u v) (P ∘ T.punctureLabels v))
  (hSmooth : ∀ v, ContMDiffOn (𝓘(ℝ, (Fin T.bodyCount → ℝ) × ℂ).prod I)
    (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x : ((Fin T.bodyCount → ℝ) × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
      x.2 (((D x.1.1 v).complexStructure x.1.2).toEndomorphism x.2))
    ({p : (Fin T.bodyCount → ℝ) × ℂ | p.2 ∈ (T.bodyDomains hT p.1 v).surface} ×ˢ univ))

/-- The actual positive normalized surface of the selected moving radii. -/
def compressedNormalizedBodySurface : Set (B × ℂ) :=
  {p | SewingPositive p.1 ∧ p.2 ∈ (T.affineNormalizedBodyParent hT (Q p.1)).val.surface}

local notation "S" => T.compressedNormalizedBodySurface hT R

include h₀ hInput hOutput hPlateau hSmooth in
set_option maxHeartbeats 1900000 in
/-- The normalized family recovers the already selected component fields on every full cut. -/
theorem exists_compressedNormalizedBodySelectedStructure (hEdges : 0 < T.edges) :
    ∃ J : (B × ℂ) → SmoothAlmostComplexStructure I M,
      (∀ u, form.Compatible (J u)) ∧
      ContMDiffOn (𝓘(ℝ, B × ℂ).prod I) Target ∞
        (fun x : (B × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E) (E := Endo)
          x.2 ((J x.1).toEndomorphism x.2)) (S ×ˢ univ) ∧
      ∀ (p : B) (hp : SewingPositive p) (v : Fin (T.edges + 1)) (z : ℂ),
        let q := Q p
        let hq := T.affineBodyCompressedParametersWith_positive hT R p hp
        let C := (Tᵦ p).affineCenteredCutFamily (hᵦ p) (R p.2) q hq
          (T.affineBodyCompressedParametersWith_inner_lt_outer hT R p hp)
        z ∈ C.region v → J (p,(T.affineNormalizedBodyGauge hT v q hq).toFun z) = (D p.2 v).complexStructure z := by
  obtain ⟨J,hJ,hJS,hJP⟩ := T.exists_affineBodyCenteredSelectedStructure hT R P h₀ D hInput hOutput hPlateau hSmooth
  let c (x : B × ℂ) : B × ℂ := (Q x.1,x.2)
  let F (x : B × ℂ) : B × ℂ := (x.1,(T.affineBodyNormalizerInverse hT ∘ c) x)
  have hC : ContDiff ℝ ∞ c :=
    ((T.affineBodyCompressedParametersWith_contDiff hT R hInput hOutput).comp contDiff_fst).prodMk contDiff_snd
  have hF : ContDiffOn ℝ ∞ F S := by
    intro x hx
    obtain ⟨hp,hy⟩ := hx
    let hq := T.affineBodyCompressedParametersWith_positive hT R x.1 hp
    exact (contDiffAt_fst.prodMk ((T.affineBodyNormalizerInverse_contDiffAt hT (Q x.1) hq hy).comp x hC.contDiffAt)).contDiffWithinAt
  have hMap : MapsTo F S (T.affineBodyCenteredSurface hT R) := by
    intro x hx
    obtain ⟨hp,hy⟩ := hx
    let q := Q x.1
    let hq := T.affineBodyCompressedParametersWith_positive hT R x.1 hp
    refine ⟨hp,?_⟩
    change T.affineBodyNormalizerInverse hT (q,x.2) ∈ _
    rw [T.affineBodyNormalizerInverse_eq_actual hT hEdges q hq hy]
    have H := T.affineBodyNormalizer_inv_mem_surface hT q hq hy
    rw [T.affineBodyPositiveDomain_surface hT q hq] at H
    exact H
  refine ⟨J ∘ F,fun _ ↦ hJ _, ?_,?_⟩
  · have hProj : MapsTo (Prod.fst : (B × ℂ) × M → B × ℂ) (S ×ˢ univ) S := fun _ hx ↦ hx.1
    have H : ContMDiffOn (𝓘(ℝ, B × ℂ).prod I) (𝓘(ℝ, B × ℂ).prod I) ∞
        (fun x : (B × ℂ) × M ↦ (F x.1,x.2)) (S ×ˢ univ) :=
      (hF.contMDiffOn.comp contMDiffOn_fst hProj).prodMk contMDiffOn_snd
    exact hJS.comp H (fun _ hx ↦ ⟨hMap hx.1,hx.2⟩)
  · intro p hp v z
    dsimp only
    intro hz
    let q := Q p
    let hq := T.affineBodyCompressedParametersWith_positive hT R p hp
    let A := (Tᵦ p).affineContract (hᵦ p) q (fun e ↦ (hq e).le)
    let y := (A.gauge v).toFun z
    let Dp := T.affineBodyPositiveDomain hT q hq
    let N := stableNormalizer (T.sewnArity_stable hT) Dp
    have hRegion : y ∈ (Tᵦ p).affineCenteredImageRegion (hᵦ p) (R p.2) q hq v := by
      rw [← (Tᵦ p).affineCenteredCutFamily_image_eq (hᵦ p) (R p.2) q hq
        (T.affineBodyCompressedParametersWith_inner_lt_outer hT R p hp) v]
      exact ⟨z,hz,rfl⟩
    have hy : y ∈ Dp.surface := by rw [T.affineBodyPositiveDomain_surface hT q hq]; exact hRegion.1
    have hN : N.toFun y ∈ (T.affineNormalizedBodyParent hT q).val.surface := by
      rw [T.affineNormalizedBodyParent_positive hT q hq]
      exact PolygonDomain.mapsTo_surface_of_punctures N (stableNormalizer_puncture _ Dp) hy
    have hGauge : (T.affineNormalizedBodyGauge hT v q hq).toFun z = N.toFun y := rfl
    change J (p,T.affineBodyNormalizerInverse hT (q,(T.affineNormalizedBodyGauge hT v q hq).toFun z)) = _
    rw [hGauge, T.affineBodyNormalizerInverse_eq_actual hT hEdges q hq hN, N.inverse.1 hy.1]
    exact hJP p hp v z hz

end JainFirst.NativeInterface.V2.DomainTree

