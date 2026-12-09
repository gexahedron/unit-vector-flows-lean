module

public import JainFirst.Floer.AffineMovingPlateauHamiltonians
public import JainFirst.Floer.AffineNormalizedBodySelectedStructures
public import JainFirst.Floer.AffineHarmonicBodyParameters
import all JainFirst.Floer.AffineNormalizedBodySelectedStructures
import all JainFirst.Floer.AffineMovingSewingCompression
import all JainFirst.Floer.AffineSewingCompression
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.Floer.AffineHarmonicBodyParameters
import all JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.NativeInterface.V2.AffineTreeFibreEnds

/-! Actual positive normalized polygon data from the shared harmonic selection. -/

open Bundle Complex Function Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  (T : DomainTree O) (hT : T.Valid) (P : O × O → StripData form) (h₀ : form.Compatible J₀)
  (D : ∀ (u : Fin T.bodyCount → ℝ) (v : Fin (T.edges + 1)), PolygonData (T.bodyDomains hT u v) form)

local notation "B" => SewingParameters T.edges T.bodyCount
local notation "R" => T.affineHarmonicBodyEndRadii hT
local notation "Q" => T.affineHarmonicBodyCompressedParameters hT
local notation "Dᵦ" => T.bodyDomains hT
local notation "U" => (fun p : B ↦ T.withComponentDomains (T.bodyDomains hT (Prod.snd p)))
local notation "hU" => (fun p : B ↦ withComponentDomains_valid hT (T.bodyDomains hT (Prod.snd p)))
local notation "K" => T.compressedNormalizedBodySelectedAdditiveForm hT D (fun v ↦ P ∘ T.punctureLabels v) R
local notation "Endo" => (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
local notation "Tar" => I.prod (𝓘(ℝ, E →L[ℝ] E))

variable
  (hH : ∀ u v, (T.affineHarmonicBodyEndRadii hT u v).HamiltonianPlateaus (D u v) (P ∘ T.punctureLabels v))
  (hJ : ∀ u v, (T.affineHarmonicBodyEndRadii hT u v).StructurePlateaus (D u v) (P ∘ T.punctureLabels v))
  (hKs : ∀ (v : Fin (T.edges + 1)) (w : ℂ),
    ContMDiffOn (𝓘(ℝ,SewingParameters T.edges T.bodyCount).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun p : SewingParameters T.edges T.bodyCount × ℂ × M ↦ (D p.1.2 v).hamiltonianForm p.2.1 p.2.2 w)
      {p | p.2.1 ∈ (T.bodyDomains hT p.1.2 v).surface})
  (hJs : ∀ v, ContMDiffOn (𝓘(ℝ, (Fin T.bodyCount → ℝ) × ℂ).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
    (fun x : ((Fin T.bodyCount → ℝ) × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
      x.2 (((D x.1.1 v).complexStructure x.1.2).toEndomorphism x.2))
    ({p : (Fin T.bodyCount → ℝ) × ℂ | p.2 ∈ (T.bodyDomains hT p.1 v).surface} ×ˢ univ))

include h₀ hH hJ hKs hJs in
set_option maxHeartbeats 2100000 in
/-- The canonical additive Hamiltonian and the compatible structures give
actual polygons on the same positive normalized chart, with both exact
selected source pullbacks and the common harmonic end charts. -/
theorem exists_compressedNormalizedHarmonicPolygonData (hEdges : 0 < T.edges) :
    ∃ J : (B × ℂ) → SmoothAlmostComplexStructure I M,
      ContMDiffOn (𝓘(ℝ,B × ℂ).prod I) Tar ∞
        (fun w : (B × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E) (E := Endo)
          w.2 ((J w.1).toEndomorphism w.2)) (T.compressedNormalizedBodySurface hT R ×ˢ univ) ∧
      ∀ (p : B) (hp : SewingPositive p),
        let q := Q p
        let hq := T.affineBodyCompressedParametersWith_positive hT R p hp
        let d := (T.affineNormalizedBodyParent hT q).val
        let C := (U q).affineCenteredCutFamily (hU q) (R q.2) q hq
          (T.affineBodyCompressedParametersWith_inner_lt_outer_actual hT R p hp)
        ∃ F : PolygonData d form,
          (∀ z x, F.hamiltonianForm z x = K p z x) ∧
          (∀ z, F.complexStructure z = J (p,z)) ∧
          (∀ i, F.endChart i = (harmonicAffineEndRadii d (T.sewnArity_stable hT)).chart i) ∧
          ∀ v z, z ∈ C.region v →
            let g := T.affineNormalizedBodyGauge hT v q hq
            (∀ x w, F.hamiltonianForm (g.toFun z) x (fderivWithin ℝ g.toFun closedDisc z w) =
              (D p.2 v).hamiltonianForm z x w) ∧ F.complexStructure (g.toFun z) = (D p.2 v).complexStructure z := by
  let hIn := T.affineHarmonicBodyEndRadii_input_contDiff hT
  let hOut := T.affineHarmonicBodyEndRadii_output_contDiff hT
  obtain ⟨J,hComp,hSmooth,hJpull⟩ := T.exists_compressedNormalizedBodySelectedStructure
    hT R P h₀ D hIn hOut hJ hJs hEdges
  have hKsm := T.compressedNormalizedBodySelectedAdditiveForm_smooth hT D
    (fun v ↦ P ∘ T.punctureLabels v) hKs R hIn hOut hEdges
  refine ⟨J,hSmooth,?_⟩
  intro p hp
  dsimp only
  let q := Q p
  let hq := T.affineBodyCompressedParametersWith_positive hT R p hp
  let d := (T.affineNormalizedBodyParent hT q).val
  have hKslice (v : ℂ) : ContMDiffOn (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞
      (fun w : ℂ × M ↦ K p w.1 w.2 v) (d.surface ×ˢ univ) := by
    let f (w : ℂ × M) : B × ℂ × M := (p,w)
    have hf : ContMDiff (𝓘(ℝ,ℂ).prod I) (𝓘(ℝ,B).prod (𝓘(ℝ,ℂ).prod I)) ∞ f :=
      contMDiff_const.prodMk contMDiff_id
    exact (hKsm v).comp hf.contMDiffOn (fun _ hw ↦ ⟨hp,hw.1⟩)
  have hJslice : ContMDiffOn (𝓘(ℝ,ℂ).prod I) Tar ∞
      (fun w : ℂ × M ↦ TotalSpace.mk' (E →L[ℝ] E) (E := Endo)
        w.2 ((J (p,w.1)).toEndomorphism w.2)) (d.surface ×ˢ univ) := by
    let f (w : ℂ × M) : (B × ℂ) × M := ((p,w.1),w.2)
    have hf : ContMDiff (𝓘(ℝ,ℂ).prod I) (𝓘(ℝ,B × ℂ).prod I) ∞ f :=
      (contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd
    exact hSmooth.comp hf.contMDiffOn (fun _ hw ↦ ⟨⟨hp,hw.1⟩,hw.2⟩)
  let r := harmonicAffineEndRadii d (T.sewnArity_stable hT)
  let F : PolygonData d form :=
    { hamiltonianReal := fun z x ↦ K p z x 1
      hamiltonianImag := fun z x ↦ K p z x Complex.I
      smoothReal := hKslice 1
      smoothImag := hKslice Complex.I
      complexStructure := fun z ↦ J (p,z)
      smoothStructure := hJslice
      compatible := fun z _ ↦ hComp (p,z)
      endChart := r.chart
      separatedEnds := r.chart_separated }
  have hForm (z : ℂ) (x : M) : F.hamiltonianForm z x = K p z x := by
    ext w
    rw [PolygonData.hamiltonianForm_apply]
    have h : w.re • (1 : ℂ) + w.im • Complex.I = w := by
      apply Complex.ext <;> simp [Complex.real_smul]
    change w.re * K p z x 1 + w.im * K p z x Complex.I = K p z x w
    conv_rhs => rw [← h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  refine ⟨F,hForm,fun _ ↦ rfl,fun _ ↦ rfl,?_⟩
  intro v z hz
  have hPair (e : Fin T.edges) : (P ∘ T.punctureLabels (T.parent e)) (T.slot e).succ =
      (P ∘ T.punctureLabels e.succ) 0 := congrArg P (nodalInput_labels hT e)
  refine ⟨fun x w ↦ ?_, hJpull p hp v z hz⟩
  rw [hForm]
  exact T.compressedNormalizedBodySelectedAdditiveForm_pullback hT D
    (fun v ↦ P ∘ T.punctureLabels v) R hH hPair p hp v x w hz

end JainFirst.NativeInterface.V2.DomainTree

