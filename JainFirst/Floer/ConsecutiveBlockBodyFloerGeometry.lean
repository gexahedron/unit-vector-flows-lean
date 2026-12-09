module

public import JainFirst.Floer.ConsecutiveBlockBodyStructureFamilies
public import JainFirst.Floer.ConsecutiveBlockSmoothDomain
import all JainFirst.Floer.V3.Coherence
import all JainFirst.Floer.PolygonFilling
import all JainFirst.Floer.Polygon

/-! Install the compatible interior profile while preserving actual pairs, ends and expansions. -/

open Bundle Complex Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M} {J₀ : SmoothAlmostComplexStructure I M}
  (P : O → O → StripData form) (h₀ : form.Compatible J₀) (J : ℂ → SmoothAlmostComplexStructure I M)
  (hJ : ∀ q, form.Compatible (J q))
  (hJs : ContMDiff (𝓘(ℝ,ℂ).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
    (fun p : ℂ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 ((J p.1).toEndomorphism p.2)))

include hJs in
theorem blockBodyStructure_smooth {n : ℕ} (X : Fin (n+1) → O) (d : PolygonDomain n) :
    ContMDiffOn (𝓘(ℝ,ℂ).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun p : ℂ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
        ((blockBodyStructure P X h₀ J hJ d p.1).toEndomorphism p.2)) (d.surface ×ˢ univ) := by
  have hModel := blockBodyStructure_family_smooth P X h₀
    (d := fun _ : ℝ ↦ d) (U := univ) isOpen_univ contDiffOn_const
    (fun _ ↦ J) (fun _ ↦ hJ) (hJs.comp contMDiff_snd)
  have hLift : ContMDiff (𝓘(ℝ,ℂ).prod I) (𝓘(ℝ).prod (𝓘(ℝ,ℂ).prod I)) ∞
      (fun p : ℂ × M ↦ ((0 : ℝ),p)) := contMDiff_const.prodMk contMDiff_id
  exact hModel.comp hLift.contMDiffOn (fun _ hp ↦ ⟨mem_univ _,hp.1⟩)

/-- Replace the compatible target structure on a marked body. The covector and the full
conformal half-strip charts are the original ones. -/
def blockBodyPolygonData {n : ℕ} (X : Fin (n+1) → O) {d : PolygonDomain n} (D : PolygonData d form) :
    PolygonData d form where
  hamiltonianReal := D.hamiltonianReal
  hamiltonianImag := D.hamiltonianImag
  smoothReal := D.smoothReal
  smoothImag := D.smoothImag
  complexStructure := blockBodyStructure P X h₀ J hJ d
  smoothStructure := blockBodyStructure_smooth P h₀ J hJ hJs X d
  compatible z _ := blockBodyStructure_compatible P X h₀ J hJ d z
  endChart := D.endChart
  separatedEnds := D.separatedEnds

private def blockBodyExpansion {n : ℕ} (X : Fin (n+1) → O) {d : PolygonDomain n}
    {D : PolygonData d form} (A : PolygonExpansion D) :
    PolygonExpansion (blockBodyPolygonData P h₀ J hJ hJs X D) where
  beginAngle := A.beginAngle
  endAngle := A.endAngle
  angleRange := A.angleRange
  ordered := A.ordered
  embed := A.embed
  isEmbedding := A.isEmbedding
  range_embed := A.range_embed
  side_embed := A.side_embed
  endLimit := A.endLimit

/-- Keep the chosen Hamiltonian data and pairs, and install the compatible profile on the
stable polygons in the same expansions. -/
def blockBodyFloerGeometry (D : FloerGeometry (form := form) L) : FloerGeometry (form := form) L where
  pairData := D.pairData
  polygonData n X d := if 2 ≤ n then blockBodyPolygonData P h₀ J hJ hJs X (D.polygonData n X d)
    else D.polygonData n X d
  expand n X d := by
    split
    · exact blockBodyExpansion P h₀ J hJ hJs X (D.expand n X d)
    · exact D.expand n X d
  degree := D.degree

variable (D : FloerGeometry (form := form) L)

local notation "F" => blockBodyFloerGeometry P h₀ J hJ hJs D

theorem blockBodyFloerGeometry_pairData : (F).pairData = D.pairData := by
  unfold blockBodyFloerGeometry
  rfl

theorem blockBodyFloerGeometry_small {n : ℕ} (hn : n < 2) (X : Fin (n+1) → O) (d : PolygonDomain n) :
    (F).polygonData n X d = D.polygonData n X d := by
  simp only [blockBodyFloerGeometry,ite_eq_right (not_le.mpr hn)]

theorem blockBodyFloerGeometry_structure {n : ℕ} (hn : 2 ≤ n) (X : Fin (n+1) → O) (d : PolygonDomain n) :
    ((F).polygonData n X d).complexStructure = blockBodyStructure P X h₀ J hJ d := by
  simp only [blockBodyFloerGeometry,ite_eq_left hn,blockBodyPolygonData]

theorem blockBodyFloerGeometry_real {n : ℕ} (X : Fin (n+1) → O) (d : PolygonDomain n) :
    ((F).polygonData n X d).hamiltonianReal = (D.polygonData n X d).hamiltonianReal := by
  by_cases hn : 2 ≤ n
  · simp only [blockBodyFloerGeometry,ite_eq_left hn,blockBodyPolygonData]
  · simp only [blockBodyFloerGeometry,ite_eq_right hn]

theorem blockBodyFloerGeometry_imag {n : ℕ} (X : Fin (n+1) → O) (d : PolygonDomain n) :
    ((F).polygonData n X d).hamiltonianImag = (D.polygonData n X d).hamiltonianImag := by
  by_cases hn : 2 ≤ n
  · simp only [blockBodyFloerGeometry,ite_eq_left hn,blockBodyPolygonData]
  · simp only [blockBodyFloerGeometry,ite_eq_right hn]

theorem blockBodyFloerGeometry_chart {n : ℕ} (X : Fin (n+1) → O) (d : PolygonDomain n) :
    ((F).polygonData n X d).endChart = (D.polygonData n X d).endChart := by
  by_cases hn : 2 ≤ n
  · simp only [blockBodyFloerGeometry,ite_eq_left hn,blockBodyPolygonData]
  · simp only [blockBodyFloerGeometry,ite_eq_right hn]

/-- Smoothness in the actual varying marked bodies follows with the same covector and charts. -/
theorem blockBodyFloerGeometry_smoothDomainDependence (hD : Floer.V3.SmoothDomainDependence D) :
    Floer.V3.SmoothDomainDependence (F) := by
  intro m n X d U hU hd
  have h := hD m n X d U hU hd
  by_cases hn : 2 ≤ n+1
  · have hJ' := blockBodyStructure_family_smooth P X h₀ hU hd (fun _ ↦ J) (fun _ ↦ hJ) (hJs.comp contMDiff_snd)
    refine ⟨h.1.congr ?_,h.2.1.congr ?_,hJ'.congr ?_,fun i ↦ (h.2.2.2 i).congr ?_⟩
    · intro p _
      rw [blockBodyFloerGeometry_real]
    · intro p _
      rw [blockBodyFloerGeometry_imag]
    · intro p _
      rw [blockBodyFloerGeometry_structure P h₀ J hJ hJs D hn]
    · intro p _
      rw [blockBodyFloerGeometry_chart]
  · have hSmall (a : Fin m → ℝ) : (F).polygonData (n+1) X (d a) = D.polygonData (n+1) X (d a) :=
      blockBodyFloerGeometry_small P h₀ J hJ hJs D (not_le.mp hn) X (d a)
    simpa only [hSmall] using h

end JainFirst.NativeInterface.V2

