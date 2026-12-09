module

public import JainFirst.Floer.ConsecutiveBlockSeedFamily
public import JainFirst.NativeInterface.Data
public import JainFirst.Floer.StructureChartReadback
import all JainFirst.NativeInterface.Data

/-! The full covector depends smoothly on the parameter, spatial point, tangent and target. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable {A E H M O : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (η : ℕ → A → ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ r v, ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
    (fun p : A × ℂ × M ↦ η r p.1 p.2.1 p.2.2 v))

omit [IsManifold I ∞ M] in
include hη in
theorem blockSeedFamilyParameter_smooth (a : A) (r : ℕ) (v : ℂ) :
    ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η r a p.1 p.2 v) :=
  (hη r v).comp (contMDiff_const.prodMk contMDiff_id)

/-- The single Hilbert or Banach parameter changes only the smooth stable covectors. -/
def blockSeedParameterGeometry (D : FloerGeometry (form := form) L) (a : A) : FloerGeometry (form := form) L :=
  blockSeedFamilyFloerGeometry (fun r ↦ η r a) (blockSeedFamilyParameter_smooth η hη a) D

set_option maxHeartbeats 1600000 in
theorem blockSeedParameterGeometry_oneForm_smooth (D : FloerGeometry (form := form) L)
    {n : ℕ} (X : Fin (n+1) → O) (d : PolygonDomain n) :
    ContMDiffOn (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod (𝓘(ℝ,ℂ).prod I))) 𝓘(ℝ) ∞
      (fun q : A × ℂ × ℂ × M ↦ NativeInterface.oneForm
        ((blockSeedParameterGeometry η hη D q.1).polygonData n X d) q.2.1 q.2.2.1 q.2.2.2)
      (univ ×ˢ d.surface ×ˢ univ ×ˢ univ) := by
  let G := 𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)
  let Q := 𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod (𝓘(ℝ,ℂ).prod I))
  let S : Set (A × ℂ × M) := univ ×ˢ d.surface ×ˢ univ
  let T : Set (A × ℂ × ℂ × M) := univ ×ˢ d.surface ×ˢ univ ×ˢ univ
  let D₀ := D.polygonData n X d
  let D₁ (a : A) := (blockSeedParameterGeometry η hη D a).polygonData n X d
  have hC (v : ℂ) : ContMDiffOn G 𝓘(ℝ) ∞
      (fun q : A × ℂ × M ↦ (D₁ q.1).hamiltonianForm q.2.1 q.2.2 v) S := by
    have hPr : ContMDiff G (𝓘(ℝ,ℂ).prod I) ∞ (Prod.snd : A × ℂ × M → ℂ × M) := contMDiff_snd
    have hMap : MapsTo (Prod.snd : A × ℂ × M → ℂ × M) S (d.surface ×ˢ univ) := fun _ h ↦ h.2
    have hR := D₀.smoothReal.comp hPr.contMDiffOn hMap
    have hI := D₀.smoothImag.comp hPr.contMDiffOn hMap
    have hBase : ContMDiffOn G 𝓘(ℝ) ∞ (fun q : A × ℂ × M ↦ D₀.hamiltonianForm q.2.1 q.2.2 v) S := by
      simp only [PolygonData.hamiltonianForm_apply]
      exact (contMDiffOn_const.mul hR).add (contMDiffOn_const.mul hI)
    have hSeed := blockSeedFamilyHamiltonian_moving_smooth η hη (d := fun _ : A ↦ d)
      (U := univ) isOpen_univ contDiffOn_const v
    refine (hBase.add (hSeed.mono (fun _ h ↦ ⟨h.1,h.2.1⟩))).congr ?_
    intro q _
    simp only [D₁,blockSeedParameterGeometry,blockSeedFamilyFloerGeometry_form,add_apply,D₀,Pi.add_apply]
  let read (q : A × ℂ × ℂ × M) : A × ℂ × M := (q.1,q.2.1,q.2.2.2)
  have hRead : ContMDiff Q G ∞ read :=
    contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
      (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)))
  have hMaps : MapsTo read T S := fun _ h ↦ ⟨h.1,h.2.1,h.2.2.2⟩
  have hV : ContMDiff Q 𝓘(ℝ,ℂ) ∞ (fun q : A × ℂ × ℂ × M ↦ q.2.2.1) :=
    contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)
  have hR : ContMDiff Q 𝓘(ℝ) ∞ (fun q : A × ℂ × ℂ × M ↦ q.2.2.1.re) :=
    Complex.reCLM.contDiff.contMDiff.comp hV
  have hI : ContMDiff Q 𝓘(ℝ) ∞ (fun q : A × ℂ × ℂ × M ↦ q.2.2.1.im) :=
    Complex.imCLM.contDiff.contMDiff.comp hV
  refine ((hR.contMDiffOn.mul ((hC 1).comp hRead.contMDiffOn hMaps)).add
    (hI.contMDiffOn.mul ((hC Complex.I).comp hRead.contMDiffOn hMaps))).congr ?_
  intro q _
  simp only [read,D₁,oneForm,PolygonData.hamiltonianForm_apply,one_re,one_im,I_re,I_im,one_mul,zero_mul,add_zero,zero_add]
  rfl

/-- The actual tangent endomorphism remains smooth jointly with this parameter. -/
theorem blockSeedParameterGeometry_structure_smooth (D : FloerGeometry (form := form) L)
    {n : ℕ} (X : Fin (n+1) → O) (d : PolygonDomain n) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun q : A × ℂ × E ↦ inTangentCoordinates I I id id
      (((blockSeedParameterGeometry η hη D q.1).polygonData n X d).complexStructure q.2.1).toEndomorphism
        x₀ ((extChartAt I x₀).symm q.2.2)) (univ ×ˢ d.surface ×ˢ (extChartAt I x₀).target) := by
  have h := structureFamily_contDiffOn_inTangentCoordinates ((D.polygonData n X d).complexStructure)
    d.surface (D.polygonData n X d).smoothStructure x₀
  let S : Set (A × ℂ × E) := univ ×ˢ d.surface ×ˢ (extChartAt I x₀).target
  have hPr : ContDiff ℝ ∞ (Prod.snd : A × ℂ × E → ℂ × E) := contDiff_snd
  have hMap : MapsTo (Prod.snd : A × ℂ × E → ℂ × E) S (d.surface ×ˢ (extChartAt I x₀).target) :=
    fun _ hp ↦ hp.2
  refine (h.comp hPr.contDiffOn hMap).congr ?_
  intro q _
  simp only [blockSeedParameterGeometry,blockSeedFamilyFloerGeometry_structure,Function.comp_apply]

end JainFirst.NativeInterface.V2
