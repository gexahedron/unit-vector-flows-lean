module

public import JainFirst.Floer.PolygonFamilyDifferentials
public import JainFirst.Floer.SewingGaugeInverseFamilies
public import JainFirst.Floer.QuadrilateralTransitionCoordinates
public import JainFirst.Floer.FirstInputOuterRestrictions
import all JainFirst.Floer.FirstInputOuterHamiltonians
import all JainFirst.Floer.FirstInputOuterRestrictions
import all JainFirst.Floer.QuadrilateralBaselineHamiltonians
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import all JainFirst.Floer.SecondInputHamiltonianModel
import all JainFirst.Floer.SecondInputHamiltonianPatches
import all JainFirst.Floer.SecondInputHamiltonianRegions
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! Joint source and parameter smoothness of the two additive sewing forms. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer CommonOutputSewing

variable {E H M O A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} [NormedAddCommGroup A] [NormedSpace ℝ A]

variable (P : O → O → StripData form) (Z : Fin 4 → O)
  (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)

private def firstFamilyForm (d : NormalizedDomain 3) (z : ℂ) (x : M) (v : ℂ) : ℝ :=
  let s := oneNodeNormalizedScale d
  let g : ℂ → ℂ := fun w ↦ firstInputInverseFormula (s, w)
  let R := twoInputTrianglePolygonData P (oneNodeRootLabels Z) J hJ
  let C := twoInputTrianglePolygonData P (oneNodeChildLabels Z) J hJ
  let N := oneNodeNeckPolygonData (pathStripData P (oneNodeRootLabels Z) 1)
  R.hamiltonianForm z x v + C.hamiltonianForm (g z) x (fderiv ℝ g z v) - N.hamiltonianForm z x v

private theorem firstFamilyForm_eq (d : NormalizedDomain 3) (h : oneNodeNormalizedScale d < 1 / 3)
    {z : ℂ} (hz : z ∈ d.val.surface) (v : ℂ) (x : M) :
    (twoInputRawFirstParentPolygonData P Z J hJ (oneNodeNormalizedScale d) (oneNodeNormalizedScale_pos d) h).hamiltonianForm
      z x v = firstFamilyForm P Z J hJ d z x v := by
  let s := oneNodeNormalizedScale d
  let hs := oneNodeNormalizedScale_pos d
  let g := oneNodeChildGauge s hs
  let f : ℂ → ℂ := fun w ↦ firstInputInverseFormula (s, w)
  let R := twoInputTrianglePolygonData P (oneNodeRootLabels Z) J hJ
  let C := twoInputTrianglePolygonData P (oneNodeChildLabels Z) J hJ
  let N := oneNodeNeckPolygonData (pathStripData P (oneNodeRootLabels Z) 1)
  have hz' : z ∈ (oneNodeRawParentDomain s hs h).surface := by rwa [oneNodeRawParentDomain_recover d h]
  have he : EqOn g.symm.toFun f (oneNodeRawParentDomain s hs h).surface :=
    fun _ hz₀ ↦ (firstInputInverseFormula_eq s hs h hz₀).symm
  have hf : ContDiffAt ℝ ∞ f z :=
    (firstInputInverseFormula_contDiffAt hs hz.1 (output_ne_one d hz)).comp z
      ((contDiffAt_const (c := s)).prodMk contDiffAt_id)
  have hd := discAutomorphism_fderivWithin_eq_formula g.symm he hz' (hf.differentiableAt (by simp))
  have hd' : fderivWithin ℝ g.invFun closedDisc z = fderiv ℝ f z := hd
  rw [twoInputRawFirstParentPolygonData_form]
  simp only [rawFirstHamiltonianForm, firstFamilyForm, sub_apply, add_apply, ContinuousLinearMap.comp_apply]
  change R.hamiltonianForm z x v +
      C.hamiltonianForm (g.invFun z) x (fderivWithin ℝ g.invFun closedDisc z v) - N.hamiltonianForm z x v =
    R.hamiltonianForm z x v + C.hamiltonianForm (f z) x (fderiv ℝ f z v) - N.hamiltonianForm z x v
  rw [show g.invFun z = f z from he hz', hd']

private theorem fixedForm_family_smooth {n : ℕ} {e : PolygonDomain n} (D : PolygonData e form)
    {d : A → NormalizedDomain 3} {U : Set A}
    (hS : ∀ a ∈ U, (d a).val.surface ⊆ e.surface) (v : ℂ) :
    ContMDiffOn ((𝓘(ℝ, A)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ D.hamiltonianForm p.2.1 p.2.2 v)
      {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).val.surface} :=
  (hamiltonianForm_smooth D v).comp contMDiffOn_snd (fun _ hp ↦ ⟨hS _ hp.1 hp.2, mem_univ _⟩)

private theorem firstFamilyForm_smooth {d : A → NormalizedDomain 3} {U : Set A} (hU : IsOpen U)
    (hD : ContDiffOn ℝ ∞ (fun a ↦ (d a).val.angle 2) U)
    (hB : ∀ a ∈ U, oneNodeNormalizedScale (d a) < 1 / 3) (v : ℂ) :
    ContMDiffOn ((𝓘(ℝ, A)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ firstFamilyForm P Z J hJ (d p.1) p.2.1 p.2.2 v)
      {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).val.surface} := by
  let s : A → ℝ := fun q ↦ oneNodeNormalizedScale (d q)
  let S : Set (A × ℂ) := {p | p.1 ∈ U ∧ p.2 ∈ (d p.1).val.surface}
  let g : A × ℂ → ℂ := fun p ↦ firstInputInverseFormula (s p.1, p.2)
  have hg (p : A × ℂ) (hp : p ∈ S) : ContDiffAt ℝ ∞ g p := by
    have hs := (oneNodeNormalizedScale_family_contDiff hD).contDiffAt (hU.mem_nhds hp.1)
    exact (firstInputInverseFormula_contDiffAt (oneNodeNormalizedScale_pos (d p.1)) hp.2.1
      (output_ne_one _ hp.2)).comp p ((hs.comp p contDiffAt_fst).prodMk contDiffAt_snd)
  have hm : MapsTo g S normalizedTriangle.surface := by
    intro p hp
    have h := hB p.1 hp.1
    have he := oneNodeRawParentDomain_recover (d p.1) h
    have hz : p.2 ∈ (oneNodeRawParentDomain (s p.1) (oneNodeNormalizedScale_pos (d p.1)) h).surface :=
      he.symm ▸ hp.2
    show firstInputInverseFormula (s p.1, p.2) ∈ normalizedTriangle.surface
    rw [firstInputInverseFormula_eq _ _ h hz]
    exact oneNodeRawChild_inv_mapsTo_surface _ _ h hz
  have hsurf (a : A) (ha : a ∈ U) : (d a).val.surface ⊆ normalizedTriangle.surface := by
    rw [← oneNodeRawParentDomain_recover (d a) (hB a ha)]
    exact oneNodeRawParent_surface_subset_root _ _ _
  have hR := fixedForm_family_smooth (twoInputTrianglePolygonData P (oneNodeRootLabels Z) J hJ) hsurf v
  have hN := fixedForm_family_smooth (oneNodeNeckPolygonData (pathStripData P (oneNodeRootLabels Z) 1))
    (fun a ha ↦ (hsurf a ha).trans oneNodeTriangle_surface_subset_neck) v
  have hC := polygonHamiltonian_pullbackFamily_smooth
    (twoInputTrianglePolygonData P (oneNodeChildLabels Z) J hJ) hg hm v
  exact (hR.add hC).sub hN

private def secondFamilyForm (d : NormalizedDomain 3) (z : ℂ) (x : M) (v : ℂ) : ℝ :=
  let r := secondInputRecoveredParameter d
  let g (i : Fin 2) (w : ℂ) : ℂ := secondInputInverseFormula i (r, w)
  let R := twoInputTrianglePolygonData P (secondInputRootLabels Z) J hJ
  let C := twoInputTrianglePolygonData P (secondInputChildLabels Z) J hJ
  let N := oneNodeSecondNeckPolygonData (pathStripData P (secondInputRootLabels Z) 2)
  R.hamiltonianForm (g 0 z) x (fderiv ℝ (g 0) z v) +
    C.hamiltonianForm (g 1 z) x (fderiv ℝ (g 1) z v) -
      N.hamiltonianForm (g 0 z) x (fderiv ℝ (g 0) z v)

private theorem secondFamilyForm_eq (d : NormalizedDomain 3)
    (h : secondInputRecoveredParameter d < secondInputOuterParameter)
    {z : ℂ} (hz : z ∈ d.val.surface) (v : ℂ) (x : M) :
    let r := secondInputRecoveredParameter d
    let hr := secondInputRecoveredParameter_pos d
    let hr' := h.trans_le secondInputOuterParameter_le_half
    (secondInputParentPolygonData P Z J hJ r hr hr' (secondInputDilation_lt_of_outer hr h)).hamiltonianForm
      z x v = secondFamilyForm P Z J hJ d z x v := by
  let r := secondInputRecoveredParameter d
  let hr := secondInputRecoveredParameter_pos d
  let hr' := h.trans_le secondInputOuterParameter_le_half
  let g := secondInputComponentGauge r hr hr'
  let f (v : Fin 2) : ℂ → ℂ := fun w ↦ secondInputInverseFormula v (r, w)
  have hz' : z ∈ (secondInputParent r hr hr').val.surface := by rwa [secondInputParent_recover d hr']
  have he (i : Fin 2) : EqOn (g i).symm.toFun (f i) (secondInputParent r hr hr').val.surface :=
    fun _ hq ↦ (secondInputInverseFormula_eq r hr hr' i hq).symm
  have hf (i : Fin 2) : ContDiffAt ℝ ∞ (f i) z :=
    (secondInputInverseFormula_contDiffAt i hr hz.1 (output_ne_one d hz)).comp z
      ((contDiffAt_const (c := r)).prodMk contDiffAt_id)
  have hd (i : Fin 2) : fderivWithin ℝ (g i).invFun closedDisc z = fderiv ℝ (f i) z :=
    discAutomorphism_fderivWithin_eq_formula (g i).symm (he i) hz' ((hf i).differentiableAt (by simp))
  dsimp only
  unfold secondInputParentPolygonData
  rw [secondInputSewnPolygonData_form]
  simp only [secondInputSewnHamiltonianForm, pullbackForm, add_apply, sub_apply, ContinuousLinearMap.comp_apply]
  have he₀ : (secondInputRootGauge r hr hr').invFun z = f 0 z := he 0 hz'
  have he₁ : (secondInputChildGauge r hr hr').invFun z = f 1 z := he 1 hz'
  have hd₀ : fderivWithin ℝ (secondInputRootGauge r hr hr').invFun closedDisc z = fderiv ℝ (f 0) z := hd 0
  have hd₁ : fderivWithin ℝ (secondInputChildGauge r hr hr').invFun closedDisc z = fderiv ℝ (f 1) z := hd 1
  unfold secondFamilyForm
  rw [he₀, hd₀, he₁, hd₁]

private theorem secondFamilyForm_smooth {d : A → NormalizedDomain 3} {U : Set A} (hU : IsOpen U)
    (hD : ContDiffOn ℝ ∞ (fun a ↦ (d a).val.angle 2) U)
    (hB : ∀ a ∈ U, secondInputRecoveredParameter (d a) < secondInputOuterParameter) (v : ℂ) :
    ContMDiffOn ((𝓘(ℝ, A)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ secondFamilyForm P Z J hJ (d p.1) p.2.1 p.2.2 v)
      {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).val.surface} := by
  let r : A → ℝ := fun q ↦ secondInputRecoveredParameter (d q)
  let S : Set (A × ℂ) := {p | p.1 ∈ U ∧ p.2 ∈ (d p.1).val.surface}
  let g (i : Fin 2) : A × ℂ → ℂ := fun p ↦ secondInputInverseFormula i (r p.1, p.2)
  have hg (i : Fin 2) (p : A × ℂ) (hp : p ∈ S) : ContDiffAt ℝ ∞ (g i) p := by
    have hr := (secondInputRecoveredParameter_family_contDiff hD).contDiffAt (hU.mem_nhds hp.1)
    exact (secondInputInverseFormula_contDiffAt i (secondInputRecoveredParameter_pos (d p.1)) hp.2.1
      (output_ne_one _ hp.2)).comp p ((hr.comp p contDiffAt_fst).prodMk contDiffAt_snd)
  have hm (i : Fin 2) : MapsTo (g i) S normalizedTriangle.surface := by
    intro p hp
    have h := (hB p.1 hp.1).trans_le secondInputOuterParameter_le_half
    have hr := secondInputRecoveredParameter_pos (d p.1)
    have he := secondInputParent_recover (d p.1) h
    have hz : p.2 ∈ (secondInputParent (r p.1) hr h).val.surface := he.symm ▸ hp.2
    show secondInputInverseFormula i (r p.1, p.2) ∈ normalizedTriangle.surface
    rw [secondInputInverseFormula_eq _ hr h i hz]
    fin_cases i
    · exact secondInputRootGauge_inv_mapsTo_surface _ hr h hz
    · exact secondInputChildGauge_inv_mapsTo_surface _ hr h hz
  have hR := polygonHamiltonian_pullbackFamily_smooth
    (twoInputTrianglePolygonData P (secondInputRootLabels Z) J hJ) (hg 0) (hm 0) v
  have hC := polygonHamiltonian_pullbackFamily_smooth
    (twoInputTrianglePolygonData P (secondInputChildLabels Z) J hJ) (hg 1) (hm 1) v
  have hN := polygonHamiltonian_pullbackFamily_smooth
    (oneNodeSecondNeckPolygonData (pathStripData P (secondInputRootLabels Z) 2)) (hg 0)
    ((hm 0).mono_right oneNodeTriangle_surface_subset_secondNeck) v
  exact (hR.add hC).sub hN

end JainFirst.NativeInterface.V2
