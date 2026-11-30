module

public import JainFirst.Floer.AffineBodyCenteredTopology
public import JainFirst.Floer.AffineStructurePlateaus
public import JainFirst.Floer.CompatibleStructureGluing
import all JainFirst.Floer.AffineBodyCenteredTopology
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.Floer.AffineMovingSewingCompression
import all JainFirst.Floer.AffineSewingCompression
import all JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.Floer.AffineStructurePlateaus
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineTreeFibreEnds

/-! Glue already selected compatible structures on the actual moving affine cuts. -/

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
local notation "U" => T.affineBodyCenteredImageRegion hT R
local notation "S" => T.affineBodyCenteredSurface hT R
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

include h₀ hInput hOutput hPlateau hSmooth in
set_option maxHeartbeats 1800000 in
/-- The prescribed compatible fields glue on every full centered cut, with
joint smoothness in the moving positive parent and exact pullback of the
same previously selected structures. -/
theorem exists_affineBodyCenteredSelectedStructure :
    ∃ J : (B × ℂ) → SmoothAlmostComplexStructure I M,
      (∀ u, form.Compatible (J u)) ∧
      ContMDiffOn (𝓘(ℝ, B × ℂ).prod I) Target ∞
        (fun x : (B × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E) (E := Endo)
          x.2 ((J x.1).toEndomorphism x.2)) (S ×ˢ univ) ∧
      ∀ (p : B) (hp : SewingPositive p) (v : Fin (T.edges + 1)) (z : ℂ),
        let q := Q p
        let hq := T.affineBodyCompressedParametersWith_positive hT R p hp
        let A := (Tᵦ p).affineContract (hᵦ p) q (fun e ↦ (hq e).le)
        let C := (Tᵦ p).affineCenteredCutFamily (hᵦ p) (R p.2) q hq
          (T.affineBodyCompressedParametersWith_inner_lt_outer hT R p hp)
        z ∈ C.region v → J (p,(A.gauge v).toFun z) = (D p.2 v).complexStructure z := by
  let F (x : B × ℂ) : B × ℂ := (Q x.1,x.2)
  let Z (v : Fin (T.edges + 1)) := T.affineBodyPathInverse hT v ∘ F
  let L (v : Fin (T.edges + 1)) (x : B × ℂ) := (D x.1.2 v).complexStructure (Z v x)
  have hF : ContDiff ℝ ∞ F :=
    ((T.affineBodyCompressedParametersWith_contDiff hT R hInput hOutput).comp contDiff_fst).prodMk contDiff_snd
  have hZ (v : Fin (T.edges + 1)) (x : B × ℂ) (hx : x ∈ U v) :
      ContDiffAt ℝ ∞ (Z v) x ∧ Z v x ∈ (d x.1.2 v).surface := by
    obtain ⟨hp,hy⟩ := T.affineBodyCenteredImageRegion_subset hT R v hx
    let q := Q x.1
    let hq := T.affineBodyCompressedParametersWith_positive hT R x.1 hp
    exact ⟨(T.affineBodyPathInverse_contDiffAt hT v q hq hy).comp x hF.contDiffAt,
      T.affineBodyPathInverse_mem_surface hT v q hq hy⟩
  have hc (v : Fin (T.edges + 1)) (x : B × ℂ) (hx : x ∈ U v) : form.Compatible (L v x) :=
    (D x.1.2 v).compatible _ (hZ v x hx).2
  have hs (v : Fin (T.edges + 1)) : ContMDiffOn (𝓘(ℝ, B × ℂ).prod I) Target ∞
      (fun x : (B × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E) (E := Endo)
        x.2 ((L v x.1).toEndomorphism x.2)) (U v ×ˢ univ) := by
    let BZ (x : B × ℂ) : Body × ℂ := (x.1.2,Z v x)
    let G (x : (B × ℂ) × M) : (Body × ℂ) × M := (BZ x.1,x.2)
    have hG : ContMDiffOn (𝓘(ℝ, B × ℂ).prod I) (𝓘(ℝ, Body × ℂ).prod I) ∞ G (U v ×ˢ univ) := by
      have hB : ContDiffOn ℝ ∞ BZ (U v) := fun x hx ↦
        ((contDiff_snd.comp contDiff_fst).contDiffAt.prodMk (hZ v x hx).1).contDiffWithinAt
      have hProj : MapsTo (Prod.fst : (B × ℂ) × M → B × ℂ) (U v ×ˢ univ) (U v) := fun _ hx ↦ hx.1
      exact (hB.contMDiffOn.comp contMDiffOn_fst hProj).prodMk contMDiffOn_snd
    exact (hSmooth v).comp hG (fun x hx ↦ ⟨(hZ v x.1 hx.1).2,hx.2⟩)
  have hMatch (v w : Fin (T.edges + 1)) (a : B × ℂ) (hv : a ∈ U v) (hw : a ∈ U w) : L v a = L w a := by
    obtain ⟨hp,hy⟩ := T.affineBodyCenteredImageRegion_subset hT R v hv
    let p := a.1
    let q := Q p
    let hq := T.affineBodyCompressedParametersWith_positive hT R p hp
    have hv' := (T.affineBodyCenteredImageRegion_slice hT R v p hp a.2).mp hv
    have hw' := (T.affineBodyCenteredImageRegion_slice hT R w p hp a.2).mp hw
    have h := (Tᵦ p).affineCenteredImageRegion_structure_eq_of_plateaus (hᵦ p) (R p.2) P (D p.2)
      (hPlateau p.2) q hq (T.affineBodyCompressedParametersWith_inner_lt_outer hT R p hp) v w hv' hw'
    dsimp only [L,Z,F,Function.comp_apply]
    rw [T.affineBodyPathInverse_eq_actual hT v q hq hy, T.affineBodyPathInverse_eq_actual hT w q hq hy]
    exact h
  obtain ⟨J,hC,hS,hE⟩ := glueCompatibleStructureFamily U (T.affineBodyCenteredImageRegion_subset hT R)
    (T.affineBodyCenteredImageRegion_open hT R hInput hOutput) (T.affineBodyCenteredImageRegion_cover hT R).ge
    h₀ L hc hs hMatch
  refine ⟨J,hC,hS,?_⟩
  intro p hp v z
  dsimp only
  intro hz
  let q := Q p
  let hq := T.affineBodyCompressedParametersWith_positive hT R p hp
  let A := (Tᵦ p).affineContract (hᵦ p) q (fun e ↦ (hq e).le)
  let C := (Tᵦ p).affineCenteredCutFamily (hᵦ p) (R p.2) q hq
    (T.affineBodyCompressedParametersWith_inner_lt_outer hT R p hp)
  let g := A.gauge v
  let y := g.toFun z
  have hy : y ∈ (Tᵦ p).affineCenteredImageRegion (hᵦ p) (R p.2) q hq v := by
    rw [← (Tᵦ p).affineCenteredCutFamily_image_eq (hᵦ p) (R p.2) q hq
      (T.affineBodyCompressedParametersWith_inner_lt_outer hT R p hp) v]
    exact ⟨z,hz,rfl⟩
  have hU : (p,y) ∈ U v := (T.affineBodyCenteredImageRegion_slice hT R v p hp y).mpr hy
  change J (p,y) = _
  rw [hE v hU]
  change (D p.2 v).complexStructure (T.affineBodyPathInverse hT v (q,y)) = _
  rw [T.affineBodyPathInverse_eq_actual hT v q hq hy.1]
  change (D p.2 v).complexStructure (g.invFun (g.toFun z)) = (D p.2 v).complexStructure z
  rw [g.inverse.1 (C.region_subset_surface v hz).1]

end JainFirst.NativeInterface.V2.DomainTree

