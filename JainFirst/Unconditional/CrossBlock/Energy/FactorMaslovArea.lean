module

public import JainFirst.Unconditional.CrossBlock.Energy.FactorWinding
public import JainFirst.Unconditional.Extraction.EnergyArea.LabelCharts
public import JainFirst.RelativeArea
public import JainFirst.TangentDeterminantSection
public import JainFirst.Floer.Disc
public import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Monotonicity of one factor brane: `FactorMaslovArea`

A factor brane is a smooth Lagrangian embedding `β : N → M` into a product of round spheres `M`, with symplectic
form `form`, read in fixed complex coordinates `e : M → Y` (`Y` a complex manifold modelled on `F`). Its geometric
tangent-determinant Maslov number of a relative class is the winding of any section of the squared determinant line
of the complex tangent atlas of `Y` pulled back along `e` (`coordDetCore e`) which on the brane lies in the positive
determinant rays of the actual tangent images `factorPlane e β x` (with respect to any reference real form); by
`complexLineSectionWinding_eq_of_rays` it does not depend on these choices. Its area is the relative integration area
of `form` with the atlas pulled back from `β` (`factorArea`).

`FactorMaslovArea` says that on every relative class of the brane the area is `π` times that Maslov number. It is a
statement about one brane. It is **not proved here**: for a compact graph stage it is the combination of the stage
Maslov calibration (`winding = 2 Σ degrees`) and the proved compact-stage area (`area = 2π Σ degrees`), see
`FactorMaslovArea.of_section` for the form in which those results enter.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CrossBlock

open JainFirst JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Rₘ" => ModuleCat.of ℤ ℝ

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SecondCountableTopology M]
  [SigmaCompactSpace M]
  {Bβ Hβ N : Type} [NormedAddCommGroup Bβ] [NormedSpace ℝ Bβ] [FiniteDimensional ℝ Bβ]
  [TopologicalSpace Hβ] {Iβ : ModelWithCorners ℝ Bβ Hβ}
  [TopologicalSpace N] [ChartedSpace Hβ N] [IsManifold Iβ ∞ N]
  {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) 1 Y]

/-! ### The brane and its atlas -/

/-- The factor brane as a brane presentation. -/
def factorBrane (β : SmoothEmbedding Iβ I ∞ N M) : BraneData I M where
  modelSpace := Bβ
  chartSpace := Hβ
  model := Iβ
  carrier := N
  embedding := β

/-- The atlas of the image pulled back from the parametrization. -/
@[instance_reducible] def factorCharts (β : SmoothEmbedding Iβ I ∞ N M) : ChartedSpace Hβ (range β) :=
  supportCharts (factorBrane β) rfl β.isSmoothEmbedding.isEmbedding

theorem factor_isManifold (β : SmoothEmbedding Iβ I ∞ N M) :
    letI := factorCharts β
    IsManifold Iβ ∞ (range β) := by
  have : IsManifold (factorBrane β).model ∞ (factorBrane β).carrier := inferInstanceAs (IsManifold Iβ ∞ N)
  exact support_isManifold (factorBrane β) rfl β.isSmoothEmbedding.isEmbedding

theorem factor_contMDiff_val (β : SmoothEmbedding Iβ I ∞ N M) :
    letI := factorCharts β
    ContMDiff Iβ I ∞ (Subtype.val : range β → M) := by
  have : IsManifold (factorBrane β).model ∞ (factorBrane β).carrier := inferInstanceAs (IsManifold Iβ ∞ N)
  exact contMDiff_support_val (factorBrane β) rfl β.isSmoothEmbedding.isEmbedding β.contMDiff

theorem factor_sigmaCompact (β : SmoothEmbedding Iβ I ∞ N M) : SigmaCompactSpace (range β) := by
  let := factorCharts β
  have : LocallyCompactSpace Hβ := Iβ.locallyCompactSpace
  have : LocallyCompactSpace (range β) := ChartedSpace.locallyCompactSpace Hβ (range β)
  infer_instance

/-- A Lagrangian map pulls the form back to zero. -/
theorem mpullback_eq_zero_of_isLagrangianMap {form : SmoothTwoForm I M} (hform : form.IsNondegenerate)
    {i : N → M} (hL : hform.IsLagrangianMap Iβ i) : mpullback Iβ I i form.1 = 0 := by
  have hiso := SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mp hL.isIsotropicMap
  funext n
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [mpullback_apply]
  have hv : (fun j ↦ mfderiv Iβ I i n (v j)) =
      ![mfderiv Iβ I i n (v 0), mfderiv Iβ I i n (v 1)] := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  have h := hiso n (v 0) (v 1)
  rw [SmoothBundleForm.eval₂_apply] at h
  exact h

theorem factor_pullback_zero (β : SmoothEmbedding Iβ I ∞ N M) (form : SmoothTwoForm I M)
    (hvan : mpullback Iβ I β form.val = 0) :
    letI := factorCharts β
    mpullback Iβ I (Subtype.val : range β → M) form.val = 0 := by
  have : IsManifold (factorBrane β).model ∞ (factorBrane β).carrier := inferInstanceAs (IsManifold Iβ ∞ N)
  exact mpullback_support_val_eq_zero (factorBrane β) rfl β.isSmoothEmbedding.isEmbedding β.contMDiff form hvan

/-! ### Area, planes and Maslov number of the factor -/

/-- **The area of the factor brane**: relative integration of `form` on `(M, range β)`, atlas pulled back from `β`. -/
def factorArea (form : SmoothTwoForm I M) (hform : mextDeriv form.val = 0) (β : SmoothEmbedding Iβ I ∞ N M)
    (hvan : mpullback Iβ I β form.val = 0) :
    (TopPair.ofSubset (X := TopCat.of M) (range β)).singularHomology Zₘ 2 ⟶ Rₘ :=
  letI := factorCharts β
  haveI := factor_isManifold β
  haveI := factor_sigmaCompact β
  relativeArea (factor_contMDiff_val β) IsEmbedding.subtypeVal form hform (factor_pullback_zero β form hvan)

/-- The actual tangent image of the factor brane in the complex coordinates `e`. -/
def factorPlane (e : M → Y) (β : SmoothEmbedding Iβ I ∞ N M) (x : N) : Submodule ℝ F :=
  (mfderiv Iβ 𝓘(ℝ, F) (e ∘ β) x).range

/-- **Monotonicity of a factor brane**: on every relative class of the brane, its relative area is `π` times its
geometric tangent-determinant Maslov number, computed with any reference real form and any section of
`coordDetCore e` lying on the brane in the positive determinant rays of the actual tangent images. -/
def FactorMaslovArea (form : SmoothTwoForm I M) (hform : mextDeriv form.val = 0) (e : C(M, Y))
    (β : SmoothEmbedding Iβ I ∞ N M) (hvan : mpullback Iβ I β form.val = 0) : Prop :=
  ∀ (R₀ : Submodule ℝ F) (h₀ : IsComplexRealForm R₀)
    (hReal : ∀ x, IsComplexRealForm (factorPlane e β x))
    (sec : ∀ p : M, (coordDetCore (F := F) e).Fiber p)
    (hsec : Continuous fun p ↦ (⟨p, sec p⟩ : (coordDetCore (F := F) e).TotalSpace))
    (hnz : ∀ p : range β, sec p.val ≠ 0)
    (_hray : ∀ x, (sec (β x) : ℂ) ∈ determinantSquareRay h₀ (hReal x))
    (B : DiscClass (M := M) (range β)),
    factorArea form hform β hvan B = Real.pi *
      (complexLineSectionWinding (determinantSquareSectionPairMap
        (P := TopPair.ofSubset (X := TopCat.of M) (range β)) (C := coordDetCore (F := F) e)
        sec hsec hnz) B : ℝ)

/-- **`FactorMaslovArea` from one reference and one section.** This is the form in which a calibration
`winding = 2 Σ deg` for one chosen section and an area formula `area = 2π Σ deg` combine. -/
theorem FactorMaslovArea.of_section (form : SmoothTwoForm I M) (hform : mextDeriv form.val = 0) (e : C(M, Y))
    (β : SmoothEmbedding Iβ I ∞ N M) (hvan : mpullback Iβ I β form.val = 0)
    {R₀ : Submodule ℝ F} (h₀ : IsComplexRealForm R₀)
    (hReal : ∀ x, IsComplexRealForm (factorPlane e β x))
    (sec : ∀ p : M, (coordDetCore (F := F) e).Fiber p)
    (hsec : Continuous fun p ↦ (⟨p, sec p⟩ : (coordDetCore (F := F) e).TotalSpace))
    (hnz : ∀ p : range β, sec p.val ≠ 0)
    (hray : ∀ x, (sec (β x) : ℂ) ∈ determinantSquareRay h₀ (hReal x))
    (h : ∀ B : DiscClass (M := M) (range β), factorArea form hform β hvan B = Real.pi *
      (complexLineSectionWinding (determinantSquareSectionPairMap
        (P := TopPair.ofSubset (X := TopCat.of M) (range β)) (C := coordDetCore (F := F) e)
        sec hsec hnz) B : ℝ)) :
    FactorMaslovArea (F := F) form hform e β hvan := by
  intro R₀' h₀' hReal' sec' hsec' hnz' hray' B
  rw [h B]
  let P := TopPair.ofSubset (X := TopCat.of M) (range β)
  have hpt (p : P.snd) : ∃ x, β x = P.map p := p.property
  choose pre hpre using hpt
  have hw : complexLineSectionWinding (determinantSquareSectionPairMap (P := P)
        (C := coordDetCore (F := F) e) sec hsec hnz) =
      complexLineSectionWinding (determinantSquareSectionPairMap (P := P)
        (C := coordDetCore (F := F) e) sec' hsec' hnz') := by
    refine complexLineSectionWinding_eq_of_rays _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) h₀ h₀'
      (fun p ↦ factorPlane e β (pre p)) (fun p ↦ hReal (pre p)) (fun p ↦ ?_) (fun p ↦ ?_)
    · change (sec (P.map p) : ℂ) ∈ _
      rw [← hpre p]
      exact hray (pre p)
    · change (sec' (P.map p) : ℂ) ∈ _
      rw [← hpre p]
      exact hray' (pre p)
  rw [hw]

/-! ### Existence of factor sections -/

/-- The factor brane as a topological pair, with its own carrier as subspace. -/
abbrev factorEmbeddedPair (β : SmoothEmbedding Iβ I ∞ N M) : TopPair.{0} :=
  TopPair.of (A := TopCat.of N) (X := TopCat.of M)
    (TopCat.ofHom (⟨β, β.contMDiff.continuous⟩ : C(N, M))) β.isSmoothEmbedding.isEmbedding

/-- A closed totally real factor brane carries a determinant section in the rays of its tangent images. -/
theorem exists_factorSection [IsManifold 𝓘(ℝ, F) ∞ Y]
    (e : C(M, Y)) (β : SmoothEmbedding Iβ I ∞ N M) (hClosed : IsClosed (range β))
    (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    (hinj : ∀ x, Function.Injective (mfderiv Iβ 𝓘(ℝ, F) (e ∘ β) x))
    (hReal : ∀ x, IsComplexRealForm (factorPlane e β x))
    {R₀ : Submodule ℝ F} (h₀ : IsComplexRealForm R₀) :
    ∃ sec : ∀ p : M, (coordDetCore (F := F) e).Fiber p,
      Continuous (fun p ↦ (⟨p, sec p⟩ : (coordDetCore (F := F) e).TotalSpace)) ∧
        ∀ x : N, (sec (β x) : ℂ) ∈ determinantSquareRay h₀ (hReal x) := by
  have hc : Topology.IsClosedEmbedding β := ⟨β.isSmoothEmbedding.isEmbedding, hClosed⟩
  let : ChartedSpace Hβ (factorEmbeddedPair β).snd := inferInstanceAs (ChartedSpace Hβ N)
  let : IsManifold Iβ ∞ (factorEmbeddedPair β).snd := inferInstanceAs (IsManifold Iβ ∞ N)
  let : NormalSpace (factorEmbeddedPair β).snd := hc.normalSpace
  let : ParacompactSpace (factorEmbeddedPair β).snd := hc.paracompactSpace
  let : NormalSpace (factorEmbeddedPair β).fst := inferInstanceAs (NormalSpace M)
  let : ParacompactSpace (factorEmbeddedPair β).fst := inferInstanceAs (ParacompactSpace M)
  exact exists_tangentDeterminantSquareSection (P := factorEmbeddedPair β) (F := F) (J := Iβ) e hClosed
    (he.comp β.contMDiff) hinj hReal h₀

end JainFirst.Unconditional.CrossBlock
