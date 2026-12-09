module

public import JainFirst.Floer.AffineCenteredJointTopology
public import JainFirst.Floer.AffineCenteredStructureOverlap
public import JainFirst.Floer.AffinePositiveStructureGluing
import all JainFirst.Floer.AffineCenteredJointTopology
import all JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.Floer.AffinePositiveHamiltonianSmooth
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.AffineTreeFibreEnds

/-! Joint compatible structures on the actual compressed positive affine fibres. -/

public noncomputable section

open Bundle Complex Filter Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  (T : DomainTree O) (hT : T.Valid) {b : ℕ} (R : T.AffineTreeEndRadii hT)
  (P : O × O → StripData form) (h₀ : form.Compatible J₀)

local notation "B" => SewingParameters T.edges b
local notation "S" => T.compressedAffinePositiveSurface hT R b
local notation "R₀" => T.affineMarginSewingParameters hT R
local notation "D" => (fun v ↦ AffineEndRadii.polygonDataWithPairStructures (R v) (P ∘ T.punctureLabels v) h₀)

/-- A single compatible family on all positive parameters for the actual centered cuts.
Its restriction in each genuine inverse affine gauge gives the original prepared structure. -/
theorem exists_compressedCenteredStructure :
    ∃ J : (B × ℂ) → SmoothAlmostComplexStructure I M,
      (∀ p, form.Compatible (J p)) ∧
      ContMDiffOn (𝓘(ℝ, B × ℂ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun p : (B × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          p.2 ((J p.1).toEndomorphism p.2)) (S ×ˢ univ) ∧
      ∀ (p : B) (hp : SewingPositive p) (v : Fin (T.edges + 1)) (z : ℂ),
        let q := R₀ p
        let hq := T.affineMarginSewingParameters_positive hT R p hp
        let g := (T.affineContract hT q (fun e ↦ (hq e).le)).gauge v
        let C := T.affineCenteredCutFamily hT R q hq (T.affineMarginSewingParameters_inner_lt_outer hT R p hp)
        z ∈ C.region v → J (p,g.toFun z) = (D v).complexStructure z := by
  let F (p : B × ℂ) : B × ℂ := (R₀ p.1,p.2)
  let U := T.compressedCenteredImageRegion hT R (b := b)
  let L (v : Fin (T.edges + 1)) := (D v).complexStructure ∘ T.affinePathInverse hT v ∘ F
  have hS (v : Fin (T.edges + 1)) : U v ⊆ S := fun _ h ↦ h.1
  have hFm : MapsTo F S (T.affinePositiveSurface hT b) := by
    rintro ⟨p,y⟩ ⟨hp,hy⟩
    exact ⟨T.affineMarginSewingParameters_positive hT R p hp,hy⟩
  have hF : ContDiff ℝ ∞ F := ((T.affineMarginSewingParameters_contDiff hT R).comp contDiff_fst).prodMk contDiff_snd
  have hFprod : ContMDiff (𝓘(ℝ, B × ℂ).prod I) (𝓘(ℝ, B × ℂ).prod I) ∞
      (fun p : (B × ℂ) × M ↦ (F p.1,p.2)) :=
    (hF.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hs (v : Fin (T.edges + 1)) : ContMDiffOn (𝓘(ℝ, B × ℂ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : (B × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((L v p.1).toEndomorphism p.2)) (U v ×ˢ univ) := by
    exact (T.affinePositiveLocalStructure_smooth hT v (D v)).comp hFprod.contMDiffOn
      (fun _ h ↦ ⟨hFm (hS v h.1),h.2⟩)
  have hc (v : Fin (T.edges + 1)) (p : B × ℂ) (hp : p ∈ U v) : form.Compatible (L v p) :=
    (D v).compatible _ (T.affinePathInverse_mapsTo_surface hT v (hFm (hS v hp)))
  have hm (v w : Fin (T.edges + 1)) (u : B × ℂ) (hv : u ∈ U v) (hw : u ∈ U w) : L v u = L w u := by
    obtain ⟨hp,hy⟩ := hS v hv
    let q := R₀ u.1
    let hq := T.affineMarginSewingParameters_positive hT R u.1 hp
    have hv' := (T.compressedCenteredImageRegion_slice hT R v u.1 hp u.2).mp hv
    have hw' := (T.compressedCenteredImageRegion_slice hT R w u.1 hp u.2).mp hw
    have hBound := T.affineMarginSewingParameters_inner_lt_outer hT R u.1 hp
    change (D v).complexStructure (T.affinePathInverse hT v (q,u.2)) =
      (D w).complexStructure (T.affinePathInverse hT w (q,u.2))
    rw [T.affinePathInverse_eq_actual hT q hq v hy, T.affinePathInverse_eq_actual hT q hq w hy]
    exact T.affineCenteredImageRegion_structure_eq hT R P h₀ q hq hBound v w hv' hw'
  obtain ⟨J,hJ,hJsm,hEq⟩ := glueCompatibleStructureFamily U hS
    (T.compressedCenteredImageRegion_open hT R) (T.compressedCenteredImageRegion_cover hT R).ge h₀ L hc hs hm
  refine ⟨J,hJ,hJsm,?_⟩
  intro p hp v z
  dsimp only
  intro hz
  let q := R₀ p
  let hq := T.affineMarginSewingParameters_positive hT R p hp
  let A := T.affineContract hT q (fun e ↦ (hq e).le)
  let g := A.gauge v
  let C := T.affineCenteredCutFamily hT R q hq (T.affineMarginSewingParameters_inner_lt_outer hT R p hp)
  let y := g.toFun z
  have hz' : z ∈ C.region v := hz
  have hyV : y ∈ T.affineCenteredImageRegion hT R q hq v := by
    rw [← T.affineCenteredCutFamily_image_eq hT R q hq (T.affineMarginSewingParameters_inner_lt_outer hT R p hp)]
    exact ⟨z,hz',rfl⟩
  have hyU : (p,y) ∈ U v := (T.compressedCenteredImageRegion_slice hT R v p hp y).mpr hyV
  have he := hEq v hyU
  change J (p,y) = (D v).complexStructure (T.affinePathInverse hT v (q,y)) at he
  rwa [T.affinePathInverse_eq_actual hT q hq v hyV.1, g.inverse.1 (C.region_subset_surface v hz').1] at he

end JainFirst.NativeInterface.V2.DomainTree

