module

public import JainFirst.Floer.SecondInputHamiltonianModel
public import JainFirst.Floer.TwoInputFirstSewing
public import JainFirst.NativeInterface.Coherence
public import JainFirst.Floer.PolygonCalculus
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-!
# Frozen sewing compatibility in common-source coordinates

A patch using the actual second-input component gauges and the checked
regions gets the constant-in-parameter component coefficients as its
smooth witnesses, including at the nodal stratum.
-/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.CommonOutputSewing

open Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

private theorem sewingCompatible_fixedTriangle (G : Geometry (form := form) L)
    (C : SewingPatch O 1 0 3 2) (T : PolygonData normalizedTriangle form)
    (hD : ∀ u, C.componentDomain u = normalizedTriangle)
    (hT : G.polygonData 2 C.componentLabels normalizedTriangle = T)
    (hSurf : ∀ w ∈ C.region, w.2 ∈ normalizedTriangle.surface)
    (hThin : C.thin ⊆ C.region)
    (hForm : ∀ u z, (u, z) ∈ C.region → SewingPositive u →
      ∀ v x, sewingPullback G C u z v x = T.hamiltonianForm z x v)
    (hJ : ∀ u z, (u, z) ∈ C.region → SewingPositive u →
      (G.polygonData 3 C.parentLabels (C.parentDomain u)).complexStructure (C.embed u z) =
        T.complexStructure z) : SewingCompatible G C := by
  let S : Set ((SewingParameters 1 0 × ℂ) × M) := C.region ×ˢ univ
  let U := (𝓘(ℝ, SewingParameters 1 0 × ℂ)).prod I
  let Z : ((SewingParameters 1 0 × ℂ) × M) → ℂ × M := fun w ↦ (w.1.2, w.2)
  have hZ : ContMDiffOn U (𝓘(ℝ, ℂ).prod I) ∞ Z S := by
    have hs : ContDiff ℝ ∞ (Prod.snd : SewingParameters 1 0 × ℂ → ℂ) := contDiff_snd
    exact (hs.contMDiff.comp_contMDiffOn contMDiffOn_fst).prodMk contMDiffOn_snd
  have hm : MapsTo Z S (normalizedTriangle.surface ×ˢ univ) :=
    fun _ h ↦ ⟨hSurf _ h.1, mem_univ _⟩
  refine ⟨fun u ↦ T.hamiltonianReal u.2, fun u ↦ T.hamiltonianImag u.2,
    fun u ↦ T.complexStructure u.2, T.smoothReal.comp hZ hm, T.smoothImag.comp hZ hm,
    T.smoothStructure.comp hZ hm, ?_, ?_, ?_⟩
  · intro u z hz hu
    refine ⟨fun x ↦ ⟨?_, ?_⟩, (hJ u z hz hu).symm⟩
    · simpa only [PolygonData.hamiltonianForm_apply, Complex.one_re, Complex.one_im, one_mul,
        zero_mul, add_zero] using (hForm u z hz hu 1 x).symm
    · simpa only [PolygonData.hamiltonianForm_apply, Complex.I_re, Complex.I_im, zero_mul,
        one_mul, zero_add] using (hForm u z hz hu Complex.I x).symm
  · intro u z _ _
    dsimp only
    rw [hD u, hT]
    exact ⟨fun _ ↦ ⟨rfl, rfl⟩, rfl⟩
  · intro u z hz hu
    dsimp only
    rw [hD u, hT]
    exact ⟨fun v x ↦ (hForm u z (hThin hz) hu v x).trans
      (PolygonData.hamiltonianForm_apply T z x v), hJ u z (hThin hz) hu⟩

/-- The exact common-source second-input data discharge the frozen perturbation
clause on any patch with the specified actual embedding and region. -/
theorem secondInputSewingCompatible_of_commonSource_data (G : Geometry (form := form) L)
    (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 1 = Y 0) (hright : X 2 = Y 2) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (i : Fin 2) (C : SewingPatch O 1 0 3 2) (r : SewingParameters 1 0 → ℝ)
    (hr : ∀ u, SewingPositive u → 0 < r u) (hr' : ∀ u, SewingPositive u → r u < 1 / 2)
    (hs : ∀ u (hu : SewingPositive u), secondInputDilation (r u) (hr u hu) < 1 / 16)
    (hParentLabels : C.parentLabels = secondInputParentLabels X Y)
    (hCompLabels : C.componentLabels = ![X, Y] i)
    (hCompDomain : ∀ u, C.componentDomain u = normalizedTriangle)
    (hParentDomain : ∀ u (hu : SewingPositive u), C.parentDomain u = (secondInputParent (r u) (hr u hu) (hr' u hu)).val)
    (hReg : ∀ w ∈ C.region, w.2 ∈ normalizedTriangle.surface)
    (hRegion : ∀ u z, (u, z) ∈ C.region → ∀ hu : SewingPositive u,
      z ∈ secondInputComponentRegion (r u) (hr u hu) i)
    (hEmbed : ∀ u (hu : SewingPositive u), EqOn (C.embed u)
      (secondInputComponentGauge (r u) (hr u hu) (hr' u hu) i).toFun normalizedTriangle.surface)
    (hThin : C.thin ⊆ C.region)
    (hT : G.polygonData 2 (![X, Y] i) normalizedTriangle = twoInputTrianglePolygonData P (![X, Y] i) J hJ)
    (hQ : ∀ u (hu : SewingPositive u),
      G.polygonData 3 (secondInputParentLabels X Y) (secondInputParent (r u) (hr u hu) (hr' u hu)).val =
        secondInputParentPolygonData P (secondInputParentLabels X Y) J hJ (r u) (hr u hu) (hr' u hu) (hs u hu)) :
    SewingCompatible G C := by
  let T := twoInputTrianglePolygonData P (![X, Y] i) J hJ
  have hT' : G.polygonData 2 C.componentLabels normalizedTriangle = T := by
    rw [hCompLabels]
    exact hT
  refine sewingCompatible_fixedTriangle G C T hCompDomain hT' hReg hThin ?_ ?_
  · intro u z hz hu v x
    let g := secondInputComponentGauge (r u) (hr u hu) (hr' u hu) i
    have hzT := hReg (u, z) hz
    have hsets : normalizedTriangle.surface ⊆ closedDisc := fun _ hw ↦ hw.1
    have hd : fderivWithin ℝ g.toFun normalizedTriangle.surface z = fderivWithin ℝ g.toFun closedDisc z :=
      ((g.differentiableWithinAt_closedDisc hzT.1).hasFDerivWithinAt.mono hsets).fderivWithin
        (normalizedTriangle.uniqueDiffOn_surface z hzT)
    have he := secondInputParentPolygonData_patch_form P X Y hleft hright J hJ
      (r u) (hr u hu) (hr' u hu) (hs u hu) i (hRegion u z hz hu) x v
    unfold sewingPullback
    rw [hParentLabels, hParentDomain u hu, hQ u hu, hCompDomain u, hEmbed u hu hzT,
      fderivWithin_congr' (hEmbed u hu) hzT, hd]
    simpa only [oneForm, PolygonData.hamiltonianForm_apply] using he
  · intro u z _ hu
    rw [hParentLabels, hParentDomain u hu, hQ u hu, secondInputParentPolygonData_complexStructure]
    exact (twoInputTrianglePolygonData_complexStructure P (![X, Y] i) J hJ z).symm

/-- The first-input patches obey the frozen condition with the same prepared triangle assignment. -/
theorem twoInputFirstSewingCompatible_of_data (G : Geometry (form := form) L)
    (P : O → O → StripData form) (X Y : Fin 3 → O) (hleft : X 0 = Y 0) (hright : X 1 = Y 2)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (i : Fin 2)
    (hT : G.polygonData 2 (![X, Y] i) normalizedTriangle = twoInputTrianglePolygonData P (![X, Y] i) J hJ)
    (hQ : ∀ u (hu : SewingPositive u), G.polygonData 3 (oneNodeParentLabels X Y) (oneNodeParentDomain u) =
      twoInputFirstParentPolygonData P (oneNodeParentLabels X Y) J hJ u hu) :
    SewingCompatible G (oneNodeSewingPatch X Y i) := by
  let C := oneNodeSewingPatch X Y i
  let T := twoInputTrianglePolygonData P (![X, Y] i) J hJ
  refine sewingCompatible_fixedTriangle G C T (fun _ ↦ rfl) hT
    (fun w hw ↦ oneNodeSewingPatch_region_surface X Y i (p := w.1) hw)
    (oneNodeSewingPatch_thin_subset_region X Y i) ?_ ?_
  · intro u z hz hu v x
    have he := twoInputFirstParentPolygonData_patch_form P X Y hleft hright J hJ u hu i hz x v
    unfold sewingPullback
    change oneForm (G.polygonData 3 (oneNodeParentLabels X Y) (oneNodeParentDomain u)) _ _ x = _
    rw [hQ u hu]
    simpa only [oneForm, PolygonData.hamiltonianForm_apply] using he
  · intro u z _ hu
    change (G.polygonData 3 (oneNodeParentLabels X Y) (oneNodeParentDomain u)).complexStructure _ = _
    rw [hQ u hu, twoInputFirstParentPolygonData_complexStructure]
    exact (twoInputTrianglePolygonData_complexStructure P (![X, Y] i) J hJ z).symm

end JainFirst.NativeInterface.V2.CommonOutputSewing
