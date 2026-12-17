module

public import JainFirst.Unconditional.CrossBlock.Energy.LowerFactor
public import JainFirst.Pairwise.MixedStageCobordismRelativeProductTangents
public import JainFirst.Pairwise.NativeCylindricalTraceMonotonicity
import all JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantCore
import all JainFirst.Pairwise.NativeCylindricalTraceMaslovCore
import all JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslovCore
import all JainFirst.Native.BlockC2RelativeNaturality
import all TauCeti.Topology.Category.TopPair
import all Mathlib.Topology.Category.TopPair

/-!
# The upper label: trace slices and remaining-factor slices

On the literal product the upper label is `L₁ = T × range Q`, the actual cylindrical trace `T ⊂ ℂ × Pair` times the
remaining factor brane `range Q ⊂ Rest`.

* **Trace slices.** For `q ∈ range Q`, the slice `x ↦ (x, q)` maps `(ℂ × Pair, T)` to `(Xₘ, L₁)`. Along it the native
  form restricts to the trace form, the full determinant line has the transitions of the trace determinant line
  (`lineCoreAlong_sliceRight`), and the tangent plane of `L₁` at `(x, q)` is `T_x T × T_q(range Q)`
  (`mixedStageCobordismRelative_upperComplexTangent_eq`; the two trace atlases are literally equal,
  `mixedStageCobordismRelative_traceAtlas_eq`), whose phase is the trace phase times the constant phase of
  `T_q(range Q)` (`maslovPhase_prod`). Hence pair area and disc Maslov number of a trace-slice class are the trace
  area and the trace Maslov number, and the proved `cylindricalTraceRelativeArea_eq_pi_mul_maslov` gives
  monotonicity on these classes (`pairDisc_traceSlice`).
* **Remaining-factor slices.** For `t ∈ T`, the slice `y ↦ (t, y)` maps `(Rest, range Q)` to `(Xₘ, L₁)`; the same
  argument with the first factor frozen reduces to `RestFactorMaslovArea` (`pairDisc_restSlice`).

A general upper class is a sum of slice classes (`UpperSliceGeneration`, a statement about the topology of the pair
only, by the Künneth theorem for the simply connected factors). Under it the upper half of `PairDiscMonotone`
follows (`pairDiscMonotone_upper_of_generation`). `UpperSliceGeneration` is **not proved here**.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Unconditional.CrossBlock

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable (D : Type) [Fintype D]
local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Rest" => (D → UnitSphere)
local notation "X₃" => (ℂ × (UnitSphere × UnitSphere))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "I₃" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))
local notation "F₂" => (ℂ × ℂ)
local notation "F₃" => (ℂ × (ℂ × ℂ))
local notation "Fᵣ" => (D → ℂ)
local notation "Fₘ" => (F₃ × Fᵣ)
local notation "Yₘ" => ((ℂ × RiemannSphereProduct) × (D → OnePoint ℂ))
local notation "TraceModel" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

local instance upperAmbientCharts : ChartedSpace Fₘ Yₘ :=
  prodChartedSpace F₃ (ℂ × RiemannSphereProduct) Fᵣ (D → OnePoint ℂ)

local instance upperAmbientManifold : IsManifold 𝓘(ℂ, Fₘ) ∞ Yₘ := by
  rw [modelWithCornersSelf_prod (E := F₃) (F := Fᵣ)]
  exact IsManifold.prod (I := 𝓘(ℂ, F₃)) (I' := 𝓘(ℂ, Fᵣ)) (ℂ × RiemannSphereProduct) (D → OnePoint ℂ)

/-! ### The remaining factor statement -/

/-- The natural complex coordinates of `Rest`. Their determinant line is literally
`squaredDeterminantCore (sphereProductComplexTangentCore D)`, the core of the stage Maslov calibrations. -/
def restFactorCoordinates : C(Rest, D → OnePoint ℂ) :=
  ⟨potentialSphereCoordinates D, (potentialSphereCoordinates D).continuous⟩

theorem restFactorForm_closed : mextDeriv (sphereProductForm D).val = 0 :=
  (SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic D).isClosed

variable {Bq Hq Nq : Type} [NormedAddCommGroup Bq] [NormedSpace ℝ Bq] [FiniteDimensional ℝ Bq]
  [TopologicalSpace Hq] {Iq : ModelWithCorners ℝ Bq Hq} [Iq.Boundaryless]
  [TopologicalSpace Nq] [ChartedSpace Hq Nq] [IsManifold Iq ∞ Nq]

/-- **Monotonicity of the remaining factor brane** `range Q ⊂ Rest` (`FactorMaslovArea` in the sphere-product
core). Not proved here. -/
def RestFactorMaslovArea (Q : SmoothEmbedding Iq (sphereProductModel D) ∞ Nq Rest)
    (hLag : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap Iq (Q : Nq → Rest)) : Prop :=
  FactorMaslovArea (F := Fᵣ) (sphereProductForm D) (restFactorForm_closed D) (restFactorCoordinates D) Q
    (mpullback_eq_zero_of_isLagrangianMap _ hLag)

theorem restFactorPlane_isRealForm (Q : SmoothEmbedding Iq (sphereProductModel D) ∞ Nq Rest)
    (hLag : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap Iq (Q : Nq → Rest)) (x : Nq) :
    IsComplexRealForm (factorPlane (F := Fᵣ) (restFactorCoordinates D) Q x) := by
  let y := Q x
  let a := sphereProductComplexCoordinateFrame D y
  have h := (SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.mp hLag x).isMaximalTotallyReal_of_compatible
    ((JainFirst.Native.Slice.Block.productStructure_compatible D).compatibleAt y)
  change IsComplexRealForm (show Submodule ℝ (D → ℂ) from (mfderiv Iq 𝓘(ℝ, D → ℂ)
    (potentialSphereCoordinates D ∘ (Q : Nq → Rest)) x).range)
  rw [mfderiv_comp x ((potentialSphereCoordinates D).mdifferentiable (by simp) _)
    (Q.contMDiff.mdifferentiable (by simp) _), ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
  have ha : (mfderiv (sphereProductModel D) 𝓘(ℝ, D → ℂ) (potentialSphereCoordinates D) y).toLinearMap
      = a.toLinearMap := by
    apply LinearMap.ext
    intro v
    exact (sphereProductComplexCoordinateFrame_apply D y v).symm
  rw [ha]
  apply (a.toLinearEquiv.isMaximalTotallyReal_map_iff ?_).2 h
  apply LinearMap.ext
  intro v
  change Complex.I • a v = a ((potentialProductStructure D).almostComplexStructureAt y v)
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  exact (sphereProductComplexCoordinateFrame_intertwines D y v).symm

theorem restFactor_mfderiv_injective (Q : SmoothEmbedding Iq (sphereProductModel D) ∞ Nq Rest) (x : Nq) :
    Function.Injective (mfderiv Iq 𝓘(ℝ, Fᵣ) (restFactorCoordinates D ∘ Q) x) :=
  ((potentialSphereCoordinates D).mfderiv_diffeomorph_comp_injective_iff (K := Iq) (by simp)).2
    (Q.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x)

/-! ### Slices of the upper label -/

variable {R : ℝ} (hR : 0 < R)

/-- The trace slice at a point `q` of the remaining factor. -/
def traceSliceMap (rest : Set Rest) (q : Rest) (hq : q ∈ rest) :
    TopPair.ofSubset (X := TopCat.of X₃) (cylindricalTrace hR) ⟶
      TopPair.ofSubset (X := TopCat.of (Xₘ D)) (cobordismFixedBoundaryUpper hR rest) :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨fun x ↦ (x, q), by fun_prop⟩) (fun _ hx ↦ ⟨hx, hq⟩)

/-- The remaining-factor slice at a point `t` of the trace. -/
def restSliceMap (rest : Set Rest) (t : X₃) (ht : t ∈ cylindricalTrace hR) :
    TopPair.ofSubset (X := TopCat.of Rest) rest ⟶
      TopPair.ofSubset (X := TopCat.of (Xₘ D)) (cobordismFixedBoundaryUpper hR rest) :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨fun y ↦ (t, y), by fun_prop⟩) (fun _ hy ↦ ⟨ht, hy⟩)

/-- **Slice generation of the upper label** (topology of the pair only): every relative class of
`(Xₘ, T × rest)` is an integral combination of images of trace-slice and remaining-factor-slice classes.
True for nonempty `rest` (Künneth for `Xₘ = (ℂ × Pair) × Rest` with simply connected factors), false for `rest = ∅`.
Not proved here. -/
def UpperSliceGeneration (rest : Set Rest) : Prop :=
  ∀ B : DiscClass (M := Xₘ D) (cobordismFixedBoundaryUpper hR rest),
    B ∈ AddSubgroup.closure
      ((⋃ (q : Rest) (hq : q ∈ rest), range (TopPair.singularHomologyMap (traceSliceMap D hR rest q hq) Zₘ 2)) ∪
        (⋃ (t : X₃) (ht : t ∈ cylindricalTrace hR),
          range (TopPair.singularHomologyMap (restSliceMap D hR rest t ht) Zₘ 2)))

/-! ### Additivity of the pair area on disc classes -/

section Additive

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hj₀ : range j₀ = L₀) (hj₁ : range j₁ = L₁)
  (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
  (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)

/-- The pair area of a label, as an additive character of its disc classes. -/
def pairDiscAreaHom (b : Bool) : DiscClass (M := Xₘ D) (stripLabels L₀ L₁ b) →+ ℝ where
  toFun := pairDiscArea D j₀ j₁ hj₀ hj₁ hL₀ hL₁ b
  map_zero' := by simp only [pairDiscArea, map_zero]
  map_add' x y := by simp only [pairDiscArea, map_add]

/-- Monotonicity of one label is inherited by the subgroup generated by classes where it holds. -/
theorem pairDisc_of_mem_closure (C : MixedStageCobordismRelativeSections D (stripLabels L₀ L₁)) (b : Bool)
    {S : Set (DiscClass (M := Xₘ D) (stripLabels L₀ L₁ b))}
    (hS : ∀ B ∈ S, pairDiscArea D j₀ j₁ hj₀ hj₁ hL₀ hL₁ b B = Real.pi * (C.discMaslov b B : ℝ))
    {B : DiscClass (M := Xₘ D) (stripLabels L₀ L₁ b)} (hB : B ∈ AddSubgroup.closure S) :
    pairDiscArea D j₀ j₁ hj₀ hj₁ hL₀ hL₁ b B = Real.pi * (C.discMaslov b B : ℝ) := by
  let φ := pairDiscAreaHom D j₀ j₁ hj₀ hj₁ hL₀ hL₁ b
  change φ B = _
  induction hB using AddSubgroup.closure_induction with
  | mem x hx => exact hS x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]; push_cast; ring
  | neg x _ hx => rw [map_neg, map_neg, hx]; push_cast; ring

end Additive

/-! ### The two kinds of slices -/

section Slices

variable [hRsmall : Fact (R < 1 / 8)]

local instance upperTraceCharts : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR hRsmall.out
local instance upperTraceManifold : IsManifold TraceModel ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR hRsmall.out

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))

/-- The tangent plane of the upper label at `(x, Q n)` is the product of the trace plane and the factor plane. -/
theorem upperPlane_eq (Q : SmoothEmbedding Iq (sphereProductModel D) ∞ Nq Rest)
    {L₀ : Set (Xₘ D)} (hj₁ : range j₁ = cobordismFixedBoundaryUpper hR (range Q))
    (C : MixedStageCobordismRelativeSections D (stripLabels L₀ (cobordismFixedBoundaryUpper hR (range Q))))
    (hC₁ : ∀ x (hx : j₁ x ∈ cobordismFixedBoundaryUpper hR (range Q)),
      C.plane true ⟨j₁ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
    (x : cylindricalTrace hR) (n : Nq) (hmem : (x.val, Q n) ∈ stripLabels L₀ (cobordismFixedBoundaryUpper hR (range Q)) true) :
    C.plane true ⟨(x.val, Q n), hmem⟩ =
      (cylindricalTraceComplexTangentPlane hR hRsmall.out x).prod
        (factorPlane (F := Fᵣ) (restFactorCoordinates D) Q n) := by
  have hx₁ : (x.val, Q n) ∈ range j₁ := hj₁ ▸ hmem
  obtain ⟨y, hy⟩ := hx₁
  have hsub : (⟨(x.val, Q n), hmem⟩ : stripLabels L₀ (cobordismFixedBoundaryUpper hR (range Q)) true) =
      ⟨j₁ y, hy ▸ hmem⟩ := Subtype.ext hy.symm
  rw [hsub, hC₁ y]
  have hup : j₁ y = cobordismFixedBoundaryUpperEmbedding hR Q (x, n) := by
    rw [hy, cobordismFixedBoundaryUpperEmbedding_apply]
  have hG := range_mfderiv_comp_eq_of_range_eq j₁.isSmoothEmbedding
    (cobordismFixedBoundaryUpperEmbedding hR Q).isSmoothEmbedding
    (hj₁.trans (cobordismFixedBoundaryUpperEmbedding_range hR Q).symm)
    (mixedStageCobordismRelativeComplexCoordinates D).contMDiff hup
  unfold mixedStageCobordismRelativeEmbeddedTangent
  rw [hG]
  have he : mixedStageCobordismRelativeComplexCoordinates D ∘ (cobordismFixedBoundaryUpperEmbedding hR Q) =
      mixedStageCobordismRelativeUpperComplexEmbedding hR Q := by
    funext z
    simp only [Function.comp_apply, mixedStageCobordismRelativeComplexCoordinates_apply,
      mixedStageCobordismRelativeUpperComplexEmbedding]
  rw [he]
  exact mixedStageCobordismRelative_upperComplexTangent_eq hR Q (x, n)

/-- **Trace slices.** On the image of a trace-slice class the pair area is `π` times the disc Maslov number; this is
the proved monotonicity of the complete trace. -/
theorem pairDisc_traceSlice (Q : SmoothEmbedding Iq (sphereProductModel D) ∞ Nq Rest)
    (hLagQ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap Iq (Q : Nq → Rest))
    {L₀ : Set (Xₘ D)} (hj₀ : range j₀ = L₀) (hj₁ : range j₁ = cobordismFixedBoundaryUpper hR (range Q))
    (C : MixedStageCobordismRelativeSections D (stripLabels L₀ (cobordismFixedBoundaryUpper hR (range Q))))
    (hC₁ : ∀ x (hx : j₁ x ∈ cobordismFixedBoundaryUpper hR (range Q)),
      C.plane true ⟨j₁ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (q : Rest) (hq : q ∈ range Q) (a : DiscClass (M := X₃) (cylindricalTrace hR)) :
    pairDiscArea D j₀ j₁ hj₀ hj₁ hL₀ hL₁ true
        (TopPair.singularHomologyMap (traceSliceMap D hR (range Q) q hq) Zₘ 2 a) =
      Real.pi * (C.discMaslov true (TopPair.singularHomologyMap (traceSliceMap D hR (range Q) q hq) Zₘ 2 a) : ℝ) := by
  have hsmall : R < 1 / 8 := hRsmall.out
  let L₁ := cobordismFixedBoundaryUpper hR (range Q)
  let τ := traceSliceMap D hR (range Q) q hq
  let fsl : C(X₃, Xₘ D) := ⟨fun x ↦ (x, q), by fun_prop⟩
  have hf : ContMDiff I₃ (Iₘ D) ∞ fsl := contMDiff_id.prodMk contMDiff_const
  have hmem (x : cylindricalTrace hR) : fsl x.val ∈ L₁ := ⟨x.property, hq⟩
  -- Area.
  have harea : pairDiscArea D j₀ j₁ hj₀ hj₁ hL₀ hL₁ true (TopPair.singularHomologyMap τ Zₘ 2 a) =
      cylindricalTraceRelativeArea hR hsmall a := by
    let c₁ := pairLabelCharts D j₀ j₁ hj₀ hj₁ 1
    have := pairLabel_isManifold D j₀ j₁ hj₀ hj₁ 1
    have := pairLabel_sigmaCompact D j₀ j₁ hj₀ hj₁ 1
    have := (isClosed_cylindricalTrace hR (by linarith)).sigmaCompactSpace
    let gfun : cylindricalTrace hR → nativeTwoLabels L₀ L₁ 1 := fun x ↦ ⟨fsl x.val, hmem x⟩
    have hg : ContMDiff TraceModel (pairBrane D j₀ j₁ 1).model ∞ gfun :=
      (pairLabel_isSmoothEmbedding D j₀ j₁ hj₀ hj₁ 1).contMDiff_iff_comp.mpr
        (hf.comp (contMDiff_cylindricalTrace_inclusion hR hsmall))
    have hform : mpullback I₃ (Iₘ D) fsl (nativeForm D).val = nativeLiftedCollarForm.val := by
      change mpullback I₃ (Iₘ D) (fun x : X₃ ↦ (id x, (fun _ : X₃ ↦ q) x))
        (nativeLiftedCollarForm.prod (sphereProductForm D)).val = _
      rw [mpullback_prodMk_twoForm contMDiff_id contMDiff_const, mpullback_id, mpullback_const_twoForm',
        add_zero]
    have hnat := relativeArea_naturality (contMDiff_cylindricalTrace_inclusion hR hsmall)
      IsEmbedding.subtypeVal (pairLabel_isSmoothEmbedding D j₀ j₁ hj₀ hj₁ 1).contMDiff IsEmbedding.subtypeVal
      hf hg (g := gfun) rfl
      nativeLiftedCollarForm cylindricalTraceAmbientForm_closed (cylindricalTrace_pullback_zero hR hsmall)
      (nativeForm D) (nativeForm_closed D) (pairLabel_pullback_zero D j₀ j₁ hj₀ hj₁ hL₀ hL₁ 1) hform
    have hmap : τ ≫ TopPair.ofSubsetMap (𝟙 (TopCat.of (Xₘ D))) (stripLabel_mapsTo_nativeTwoLabels D true) =
        continuousRelativePairMap (contMDiff_cylindricalTrace_inclusion hR hsmall) IsEmbedding.subtypeVal
          (pairLabel_isSmoothEmbedding D j₀ j₁ hj₀ hj₁ 1).contMDiff IsEmbedding.subtypeVal
          hf hg (g := gfun) rfl :=
      TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
    have h2 := ConcreteCategory.congr_hom hnat a
    rw [ModuleCat.comp_apply, ← hmap, TopPair.singularHomologyMap_comp, ModuleCat.comp_apply] at h2
    exact h2
  -- Maslov number.
  let s := determinantSquareSectionPairMap (P := TopPair.ofSubset (X := TopCat.of (Xₘ D)) (stripLabels L₀ L₁ true))
    (C := mixedStageCobordismRelativeDeterminantCore D)
    (C.value true) (C.continuous_value true) (C.ne_zero true)
  have hdisc : C.discMaslov true (TopPair.singularHomologyMap τ Zₘ 2 a) =
      complexLineSectionWinding (τ ≫ s) a := by
    change complexLineSectionWinding s (TopPair.singularHomologyMap τ Zₘ 2 a) = _
    rw [← complexLineSectionWinding_comp s τ, ModuleCat.comp_apply]
    rfl
  obtain ⟨n, hn⟩ := hq
  have hline : LineCoreAlong (mixedStageCobordismRelativeDeterminantCore D)
      (cylindricalTraceDeterminantSquareCore hR) fsl :=
    lineCoreAlong_sliceRight (E₁ := F₃) (M₁ := ℂ × RiemannSphereProduct) (E₂ := Fᵣ) (M₂ := D → OnePoint ℂ)
      ⟨mixedStageCobordismRelativeComplexCoordinates D,
        (mixedStageCobordismRelativeComplexCoordinates D).continuous⟩
      cylindricalTraceRiemannCoordinates fsl (potentialSphereCoordinates D q) (fun x ↦ by
        change mixedStageCobordismRelativeComplexCoordinates D (x, q) = _
        rw [mixedStageCobordismRelativeComplexCoordinates_apply])
  have hQre := restFactorPlane_isRealForm D Q hLagQ n
  let c := (sphereProductComplexRealReference_isComplexRealForm D).maslovPhase hQre
  have hc : c ≠ 0 := IsMaximalTotallyReal.maslovPhase_ne_zero _ _
  have hphase (x : cylindricalTrace hR) :
      c * cylindricalTraceDeterminantReference.maslovPhase (cylindricalTraceComplexTangentPlane_isRealForm hR hsmall x) =
        (mixedStageCobordismRelativeReference_isRealForm D).maslovPhase
          (C.realForm true ⟨fsl x.val, hmem x⟩) := by
    have hm : (x.val, Q n) ∈ stripLabels L₀ L₁ true := hn ▸ hmem x
    have hpl := upperPlane_eq D hR j₁ Q hj₁ C hC₁ x n hm
    have hsub : (⟨fsl x.val, hmem x⟩ : stripLabels L₀ L₁ true) = ⟨(x.val, Q n), hm⟩ :=
      Subtype.ext (Prod.ext rfl hn.symm)
    have hprod := IsMaximalTotallyReal.maslovPhase_prod cylindricalTraceDeterminantReference
      (sphereProductComplexRealReference_isComplexRealForm D)
      (cylindricalTraceComplexTangentPlane_isRealForm hR hsmall x) hQre
    rw [(mixedStageCobordismRelativeReference_isRealForm D).maslovPhase_congr
      (C.realForm true ⟨fsl x.val, hmem x⟩) (C.realForm true ⟨(x.val, Q n), hm⟩) (by rw [hsub])]
    rw [(mixedStageCobordismRelativeReference_isRealForm D).maslovPhase_congr
      (C.realForm true ⟨(x.val, Q n), hm⟩)
      ((cylindricalTraceComplexTangentPlane_isRealForm hR hsmall x).isMaximalTotallyReal_prod hQre) hpl]
    refine Eq.trans ?_ hprod.symm
    exact mul_comm _ _
  have hw : complexLineSectionWinding (τ ≫ s) = cylindricalTraceRelativeMaslov hR hsmall :=
    complexLineSectionWinding_eq_of_lineCoreAlong (P := TopPair.ofSubset (X := TopCat.of X₃) (cylindricalTrace hR))
      hline (τ ≫ s) (fun _ ↦ rfl) (cylindricalTraceDeterminantSquareSection hR hsmall)
      (cylindricalTraceDeterminantSquareSection_proj hR hsmall)
      (mixedStageCobordismRelativeReference_isRealForm D) cylindricalTraceDeterminantReference
      (fun x ↦ C.plane true ⟨fsl x.val, hmem x⟩) (fun x ↦ C.realForm true ⟨fsl x.val, hmem x⟩)
      (fun x ↦ cylindricalTraceComplexTangentPlane hR hsmall x)
      (fun x ↦ cylindricalTraceComplexTangentPlane_isRealForm hR hsmall x) c hc hphase
      (fun x ↦ C.ray true ⟨fsl x.val, hmem x⟩)
      (fun x ↦ cylindricalTraceDeterminantSquareSection_ray hR hsmall x)
  rw [harea, hdisc, hw, cylindricalTraceRelativeArea_eq_pi_mul_maslov]
  rfl

/-- **Remaining-factor slices.** On the image of a remaining-factor-slice class the pair area is `π` times the disc
Maslov number, given monotonicity of the factor brane `range Q`. -/
theorem pairDisc_restSlice (Q : SmoothEmbedding Iq (sphereProductModel D) ∞ Nq Rest)
    (hClosedQ : IsClosed (range Q))
    (hLagQ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap Iq (Q : Nq → Rest))
    (hQ : RestFactorMaslovArea D Q hLagQ)
    {L₀ : Set (Xₘ D)} (hj₀ : range j₀ = L₀) (hj₁ : range j₁ = cobordismFixedBoundaryUpper hR (range Q))
    (C : MixedStageCobordismRelativeSections D (stripLabels L₀ (cobordismFixedBoundaryUpper hR (range Q))))
    (hC₁ : ∀ x (hx : j₁ x ∈ cobordismFixedBoundaryUpper hR (range Q)),
      C.plane true ⟨j₁ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (t : X₃) (ht : t ∈ cylindricalTrace hR) (b : DiscClass (M := Rest) (range Q)) :
    pairDiscArea D j₀ j₁ hj₀ hj₁ hL₀ hL₁ true
        (TopPair.singularHomologyMap (restSliceMap D hR (range Q) t ht) Zₘ 2 b) =
      Real.pi * (C.discMaslov true (TopPair.singularHomologyMap (restSliceMap D hR (range Q) t ht) Zₘ 2 b) : ℝ) := by
  have hsmall : R < 1 / 8 := hRsmall.out
  let L₁ := cobordismFixedBoundaryUpper hR (range Q)
  let ρ := restSliceMap D hR (range Q) t ht
  let fsl : C(Rest, Xₘ D) := ⟨fun y ↦ (t, y), by fun_prop⟩
  have hf : ContMDiff (sphereProductModel D) (Iₘ D) ∞ fsl := contMDiff_const.prodMk contMDiff_id
  have hmem (y : range Q) : fsl y.val ∈ L₁ := ⟨ht, y.property⟩
  have hvan := mpullback_eq_zero_of_isLagrangianMap _ hLagQ
  -- Area.
  have harea : pairDiscArea D j₀ j₁ hj₀ hj₁ hL₀ hL₁ true (TopPair.singularHomologyMap ρ Zₘ 2 b) =
      factorArea (sphereProductForm D) (restFactorForm_closed D) Q hvan b := by
    let c₁ := pairLabelCharts D j₀ j₁ hj₀ hj₁ 1
    have := pairLabel_isManifold D j₀ j₁ hj₀ hj₁ 1
    have := pairLabel_sigmaCompact D j₀ j₁ hj₀ hj₁ 1
    let cQ := factorCharts Q
    have := factor_isManifold Q
    have := factor_sigmaCompact Q
    let gfun : range Q → nativeTwoLabels L₀ L₁ 1 := fun y ↦ ⟨fsl y.val, hmem y⟩
    have hg : ContMDiff Iq (pairBrane D j₀ j₁ 1).model ∞ gfun :=
      (pairLabel_isSmoothEmbedding D j₀ j₁ hj₀ hj₁ 1).contMDiff_iff_comp.mpr (hf.comp (factor_contMDiff_val Q))
    have hform : mpullback (sphereProductModel D) (Iₘ D) fsl (nativeForm D).val = (sphereProductForm D).val := by
      change mpullback (sphereProductModel D) (Iₘ D) (fun y : Rest ↦ ((fun _ : Rest ↦ t) y, id y))
        (nativeLiftedCollarForm.prod (sphereProductForm D)).val = _
      rw [mpullback_prodMk_twoForm contMDiff_const contMDiff_id, mpullback_id, mpullback_const_twoForm',
        zero_add]
    have hnat := relativeArea_naturality (factor_contMDiff_val Q) IsEmbedding.subtypeVal
      (pairLabel_isSmoothEmbedding D j₀ j₁ hj₀ hj₁ 1).contMDiff IsEmbedding.subtypeVal
      hf hg (g := gfun) rfl
      (sphereProductForm D) (restFactorForm_closed D) (factor_pullback_zero Q _ hvan)
      (nativeForm D) (nativeForm_closed D) (pairLabel_pullback_zero D j₀ j₁ hj₀ hj₁ hL₀ hL₁ 1) hform
    have hmap : ρ ≫ TopPair.ofSubsetMap (𝟙 (TopCat.of (Xₘ D))) (stripLabel_mapsTo_nativeTwoLabels D true) =
        continuousRelativePairMap (factor_contMDiff_val Q) IsEmbedding.subtypeVal
          (pairLabel_isSmoothEmbedding D j₀ j₁ hj₀ hj₁ 1).contMDiff IsEmbedding.subtypeVal
          hf hg (g := gfun) rfl :=
      TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
    have h2 := ConcreteCategory.congr_hom hnat b
    rw [ModuleCat.comp_apply, ← hmap, TopPair.singularHomologyMap_comp, ModuleCat.comp_apply] at h2
    exact h2
  -- Maslov number.
  let e := restFactorCoordinates D
  have hReal := restFactorPlane_isRealForm D Q hLagQ
  obtain ⟨sQ, hsQ, hrayQ⟩ := exists_factorSection e Q hClosedQ (potentialSphereCoordinates D).contMDiff
    (restFactor_mfderiv_injective D Q) hReal (sphereProductComplexRealReference_isComplexRealForm D)
  have hpt (y : range Q) : ∃ n, Q n = y.val := y.property
  choose pre hpre using hpt
  have hnzQ : ∀ p : range Q, sQ p.val ≠ 0 := fun p ↦ by
    rw [← hpre p]
    exact ne_zero_of_mem_determinantSquareRay (hrayQ (pre p))
  have hfac := hQ _ (sphereProductComplexRealReference_isComplexRealForm D) hReal sQ hsQ hnzQ hrayQ b
  let s := determinantSquareSectionPairMap (P := TopPair.ofSubset (X := TopCat.of (Xₘ D)) (stripLabels L₀ L₁ true))
    (C := mixedStageCobordismRelativeDeterminantCore D)
    (C.value true) (C.continuous_value true) (C.ne_zero true)
  have hdisc : C.discMaslov true (TopPair.singularHomologyMap ρ Zₘ 2 b) =
      complexLineSectionWinding (ρ ≫ s) b := by
    change complexLineSectionWinding s (TopPair.singularHomologyMap ρ Zₘ 2 b) = _
    rw [← complexLineSectionWinding_comp s ρ, ModuleCat.comp_apply]
    rfl
  have hline : LineCoreAlong (mixedStageCobordismRelativeDeterminantCore D) (coordDetCore (F := Fᵣ) e) fsl :=
    lineCoreAlong_sliceLeft (E₁ := F₃) (M₁ := ℂ × RiemannSphereProduct) (E₂ := Fᵣ) (M₂ := D → OnePoint ℂ)
      ⟨mixedStageCobordismRelativeComplexCoordinates D,
        (mixedStageCobordismRelativeComplexCoordinates D).continuous⟩
      e fsl (cylindricalTraceRiemannCoordinates t) (fun y ↦ by
        change mixedStageCobordismRelativeComplexCoordinates D (t, y) = _
        rw [mixedStageCobordismRelativeComplexCoordinates_apply]
        rfl)
  let x₀ : cylindricalTrace hR := ⟨t, ht⟩
  have hTre := cylindricalTraceComplexTangentPlane_isRealForm hR hsmall x₀
  let c := cylindricalTraceDeterminantReference.maslovPhase hTre
  have hc : c ≠ 0 := IsMaximalTotallyReal.maslovPhase_ne_zero _ _
  have hphase (y : range Q) :
      c * (sphereProductComplexRealReference_isComplexRealForm D).maslovPhase (hReal (pre y)) =
        (mixedStageCobordismRelativeReference_isRealForm D).maslovPhase
          (C.realForm true ⟨fsl y.val, hmem y⟩) := by
    have hm : (x₀.val, Q (pre y)) ∈ stripLabels L₀ L₁ true := (hpre y).symm ▸ hmem y
    have hpl := upperPlane_eq D hR j₁ Q hj₁ C hC₁ x₀ (pre y) hm
    have hsub : (⟨fsl y.val, hmem y⟩ : stripLabels L₀ L₁ true) = ⟨(x₀.val, Q (pre y)), hm⟩ :=
      Subtype.ext (Prod.ext rfl (hpre y).symm)
    have hprod := IsMaximalTotallyReal.maslovPhase_prod cylindricalTraceDeterminantReference
      (sphereProductComplexRealReference_isComplexRealForm D) hTre (hReal (pre y))
    rw [(mixedStageCobordismRelativeReference_isRealForm D).maslovPhase_congr
      (C.realForm true ⟨fsl y.val, hmem y⟩) (C.realForm true ⟨(x₀.val, Q (pre y)), hm⟩) (by rw [hsub])]
    rw [(mixedStageCobordismRelativeReference_isRealForm D).maslovPhase_congr
      (C.realForm true ⟨(x₀.val, Q (pre y)), hm⟩) (hTre.isMaximalTotallyReal_prod (hReal (pre y))) hpl]
    exact hprod.symm
  have hw : complexLineSectionWinding (ρ ≫ s) =
      complexLineSectionWinding (determinantSquareSectionPairMap
        (P := TopPair.ofSubset (X := TopCat.of Rest) (range Q)) (C := coordDetCore (F := Fᵣ) e)
        sQ hsQ hnzQ) :=
    complexLineSectionWinding_eq_of_lineCoreAlong hline (ρ ≫ s) (fun _ ↦ rfl) _ (fun _ ↦ rfl)
      (mixedStageCobordismRelativeReference_isRealForm D) (sphereProductComplexRealReference_isComplexRealForm D)
      (fun y ↦ C.plane true ⟨fsl y.val, hmem y⟩) (fun y ↦ C.realForm true ⟨fsl y.val, hmem y⟩)
      (fun y ↦ factorPlane (F := Fᵣ) e Q (pre y)) (fun y ↦ hReal (pre y)) c hc hphase
      (fun y ↦ C.ray true ⟨fsl y.val, hmem y⟩)
      (fun y ↦ by
        change (sQ y.val : ℂ) ∈ _
        rw [← hpre y]
        exact hrayQ (pre y))
  rw [harea, hfac, hdisc, hw]

/-- **The upper half of `PairDiscMonotone`, from monotonicity of `range Q` and slice generation.** -/
theorem pairDiscMonotone_upper_of_generation (Q : SmoothEmbedding Iq (sphereProductModel D) ∞ Nq Rest)
    (hClosedQ : IsClosed (range Q))
    (hLagQ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap Iq (Q : Nq → Rest))
    (hQ : RestFactorMaslovArea D Q hLagQ) (hGen : UpperSliceGeneration D hR (range Q))
    {L₀ : Set (Xₘ D)} (hj₀ : range j₀ = L₀) (hj₁ : range j₁ = cobordismFixedBoundaryUpper hR (range Q))
    (C : MixedStageCobordismRelativeSections D (stripLabels L₀ (cobordismFixedBoundaryUpper hR (range Q))))
    (hC₁ : ∀ x (hx : j₁ x ∈ cobordismFixedBoundaryUpper hR (range Q)),
      C.plane true ⟨j₁ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (B : DiscClass (M := Xₘ D) (stripLabels L₀ (cobordismFixedBoundaryUpper hR (range Q)) true)) :
    pairDiscArea D j₀ j₁ hj₀ hj₁ hL₀ hL₁ true B = Real.pi * (C.discMaslov true B : ℝ) := by
  refine pairDisc_of_mem_closure D j₀ j₁ hj₀ hj₁ hL₀ hL₁ C true ?_ (hGen B)
  rintro B' (hB' | hB')
  · simp only [mem_iUnion, mem_range] at hB'
    obtain ⟨q, hq, a, rfl⟩ := hB'
    exact pairDisc_traceSlice D hR j₀ j₁ Q hLagQ hj₀ hj₁ C hC₁ hL₀ hL₁ q hq a
  · simp only [mem_iUnion, mem_range] at hB'
    obtain ⟨t, ht, b, rfl⟩ := hB'
    exact pairDisc_restSlice D hR j₀ j₁ Q hClosedQ hLagQ hQ hj₀ hj₁ C hC₁ hL₀ hL₁ t ht b

end Slices

end JainFirst.Unconditional.CrossBlock
