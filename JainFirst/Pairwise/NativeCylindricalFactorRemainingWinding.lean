module

public import JainFirst.Pairwise.NativeCylindricalFactorRemainingTangents
public import JainFirst.Pairwise.MixedStageDiscClassDifference
public import JainFirst.DeterminantSquareMapRay
public import JainFirst.Unconditional.CrossBlock.Energy.SliceCore
import all JainFirst.Pairwise.MixedStageDiscClassDifference
import all JainFirst.Pairwise.MixedStageMaslovSections
import all JainFirst.DeterminantSquareMap
import all JainFirst.DeterminantSquareSection
import all JainFirst.Floer.V4.PairExistence.SphereProductTangentPlanes

/-!
# Actual determinant winding of a frozen original edge

The original stage determinant section is transported by the genuine
complex derivative of the selected-edge coordinate change. At the frozen
antidiagonal point its tangent ray is the product of a fixed real form and
the remaining factor's actual tangent ray. The squared determinant line
on this slice has exactly the remaining factor's transition functions.
Consequently the integral winding agrees on every relative class.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Pairwise.NativeCylindricalFactor

open Floer Floer.V4 NativeCylindricalReindex CylindricalGraphBraneAttachment
open JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)

local notation "D" => Dart E
local notation "RD" => RemainingDart edge
local notation "Fₖ" => (ℂ × ℂ) × (RD → ℂ)
local notation "Yₖ" => RiemannSphereProduct × (RD → OnePoint ℂ)
local notation "C₀" => sphereProductComplexTangentCore D
local notation "C₁" => pullbackBundleCore (tangentBundleCore 𝓘(ℂ, Fₖ) Yₖ)
  (compactComplexCoordinates edge)
local notation "Z₀" => squaredDeterminantCore C₀
local notation "Z₁" => squaredDeterminantCore C₁
local notation "Zᵣ" => squaredDeterminantCore (sphereProductComplexTangentCore RD)

local instance remainingWindingCharts : ChartedSpace Fₖ Yₖ :=
  prodChartedSpace (ℂ × ℂ) RiemannSphereProduct (RD → ℂ) (RD → OnePoint ℂ)

local instance remainingWindingManifold : IsManifold 𝓘(ℂ, Fₖ) ∞ Yₖ := by
  rw [modelWithCornersSelf_prod (E := ℂ × ℂ) (F := RD → ℂ)]
  exact IsManifold.prod (I := 𝓘(ℂ, ℂ × ℂ)) (I' := 𝓘(ℂ, RD → ℂ))
    RiemannSphereProduct (RD → OnePoint ℂ)

/-- The actual tangent regrouping induces a determinant map for any fixed
complex model convention. The fibre map remains its genuine determinant. -/
def remainingStageDeterminantRegrouping (a : (D → ℂ) ≃L[ℂ] Fₖ) :
    thomPair ℂ (Z₀).Fiber ⟶ thomPair ℂ (Z₁).Fiber :=
  determinantSquareThomPairMap C₀ C₁ (edgeCoordinates edge) a
    (edgeTangentRegrouping edge) (continuous_edgeTangentRegrouping edge)

theorem remainingStageDeterminantRegrouping_apply (a : (D → ℂ) ≃L[ℂ] Fₖ)
    (z : (Z₀).TotalSpace) :
    TopPair.Hom.fst (remainingStageDeterminantRegrouping edge a) z =
      (⟨edgeCoordinates edge z.proj,
        @Mul.mul ℂ inferInstance
          (determinantSquareMapCoefficient a (edgeTangentRegrouping edge) z.proj) z.2⟩ :
            (Z₁).TotalSpace) :=
  complexLineThomPairMap_fst_apply _ _ _ z

/-- A fixed reference convention carrying the original full-dart real form
to the actual frozen antidiagonal plane and a chosen remaining reference. -/
theorem exists_remainingStageReferenceEquiv (p : UnitSphere)
    {R₀ : Submodule ℝ (RD → ℂ)} (h₀ : IsComplexRealForm R₀) :
    ∃ a : (D → ℂ) ≃L[ℂ] Fₖ,
      (sphereProductComplexRealReference D).map
        (a.toLinearEquiv.toLinearMap.restrictScalars ℝ) =
          (antidiagonalRiemannTangentPlane p).prod R₀ := by
  let e := edgeFibreRegrouping edge
  have hr := JainFirst.Native.StripAnalysis.isComplexRealForm_map_modelEquiv e
    (sphereProductComplexRealReference_isComplexRealForm D)
  have ht := (antidiagonalRiemannTangentPlane_isComplexRealForm p).isMaximalTotallyReal_prod h₀
  obtain ⟨A, hA⟩ := hr.exists_linearEquiv_map_eq ht
  refine ⟨e.trans A.toContinuousLinearEquiv, ?_⟩
  change (sphereProductComplexRealReference D).map
    ((A.toLinearMap.restrictScalars ℝ).comp (e.toLinearEquiv.toLinearMap.restrictScalars ℝ)) = _
  rw [Submodule.map_comp]
  exact hA

variable {V : Type} [Fintype V] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The actual native full-stage Maslov integer restricted along the
physical remaining slice is the remaining tangent-determinant winding.
The original `G`, `φ`, full stage and relative-class map are retained. -/
theorem remainingStageSlice_maslov (s : Finset E) (p : UnitSphere)
    {R₀ : Submodule ℝ (RD → ℂ)} (h₀ : IsComplexRealForm R₀)
    (hReal : ∀ n : NativeStageCarrier (remainingActive edge s),
      IsComplexRealForm (factorPlane (F := RD → ℂ) (potentialSphereCoordinates RD)
        (remainingEmbedding edge s) n))
    (sec : ∀ q : RD → UnitSphere, (Zᵣ).Fiber q)
    (hsec : Continuous fun q ↦ (⟨q, sec q⟩ : (Zᵣ).TotalSpace))
    (hnz : ∀ q : range (remainingEmbedding edge s), sec q.val ≠ 0)
    (hray : ∀ n : NativeStageCarrier (remainingActive edge s),
      sec (remainingEmbedding edge s n) ∈ determinantSquareRay h₀ (hReal n))
    (b : DiscClass (M := RD → UnitSphere) (range (remainingEmbedding edge s))) :
    mixedStageDiscMaslov G φ (some (insert edge s))
      (TopPair.singularHomologyMap (remainingStageSlicePairMap edge s p) Zₘ 2 b) =
      complexLineSectionWinding (determinantSquareSectionPairMap
        (P := TopPair.ofSubset (X := TopCat.of (RD → UnitSphere)) (range (remainingEmbedding edge s)))
        (C := Zᵣ) sec hsec hnz) b := by
  let t := insert edge s
  let Q := remainingEmbedding edge s
  let ρ := remainingStageSlicePairMap edge s p
  let S := determinantSquareSectionPairMap
    (P := TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) (edgeStage t)) (C := Z₀)
    (mixedStageDeterminantSquareSection G φ (some t))
    (continuous_mixedStageDeterminantSquareSection G φ (some t))
    (mixedStageDeterminantSquareSection_ne_zero G φ (some t))
  let sr := determinantSquareSectionPairMap
    (P := TopPair.ofSubset (X := TopCat.of (RD → UnitSphere)) (range Q)) (C := Zᵣ) sec hsec hnz
  let pre (q : range Q) := q.property.choose
  have hpre (q : range Q) : Q (pre q) = q.val := q.property.choose_spec
  have hT := antidiagonalRiemannTangentPlane_isComplexRealForm p
  have hRef := hT.isMaximalTotallyReal_prod h₀
  obtain ⟨a, ha⟩ := exists_remainingStageReferenceEquiv edge p h₀
  let Δ := remainingStageDeterminantRegrouping edge a
  let f := (ρ ≫ S) ≫ Δ
  let g : C((RD → UnitSphere), Compact edge) :=
    ⟨fun q ↦ ((p, -p), q), continuous_const.prodMk continuous_id⟩
  have hf (q : RD → UnitSphere) : (TopPair.Hom.fst f q).proj = g q := by
    change (TopPair.Hom.fst Δ
      (TopPair.Hom.fst S (remainingStageSlice edge p q))).proj = _
    rw [remainingStageDeterminantRegrouping_apply]
    change edgeCoordinates edge (remainingStageSlice edge p q) = g q
    exact coordinates_assemble edge _
  have hline : LineCoreAlong Z₁ Zᵣ g :=
    lineCoreAlong_sliceLeft (E₁ := ℂ × ℂ) (M₁ := RiemannSphereProduct)
      (E₂ := RD → ℂ) (M₂ := RD → OnePoint ℂ)
      (compactComplexCoordinates edge)
      ⟨potentialSphereCoordinates RD, (potentialSphereCoordinates RD).continuous⟩ g
      (antidiagonalRiemannCoordinates (p, -p))
      (fun q ↦ mixedStageCobordismRelativeCompactCoordinates_apply RD ((p, -p), q))
  have hplane (q : range Q) :
      (mixedStageComplexTangentPlane G φ (some t)
        ⟨remainingStageSlice edge p q.val, remainingStageSlice_mem edge s p q⟩).map
        ((edgeTangentRegrouping edge (remainingStageSlice edge p q.val)).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        (antidiagonalRiemannTangentPlane p).prod
          (factorPlane (F := RD → ℂ) (potentialSphereCoordinates RD) Q (pre q)) := by
    have hp : remainingStageFullEmbedding edge s (p, pre q) =
        remainingStageSlice edge p q.val := by
      rw [remainingStageFullEmbedding_apply, hpre]
      rfl
    have hm : remainingStageFullEmbedding edge s (p, pre q) ∈ edgeStage t :=
      hp.symm ▸ remainingStageSlice_mem edge s p q
    simpa only [hp] using remainingStage_nativeTangent_map edge G φ s (p, pre q) hm
  have hfR (q : range Q) : (TopPair.Hom.fst f q.val).2 ∈
      determinantSquareRay hRef (hT.isMaximalTotallyReal_prod (hReal (pre q))) := by
    have h := mul_detSq_mem_determinantSquareRay_equiv
      (sphereProductComplexRealReference_isComplexRealForm D)
      (mixedStageComplexTangentPlane_isComplexRealForm G φ (some t)
        ⟨remainingStageSlice edge p q.val, remainingStageSlice_mem edge s p q⟩)
      hRef (hT.isMaximalTotallyReal_prod (hReal (pre q)))
      a (edgeTangentRegrouping edge (remainingStageSlice edge p q.val)) ha (hplane q)
      (mixedStageDeterminantSquareSection_ray G φ (some t)
        ⟨remainingStageSlice edge p q.val, remainingStageSlice_mem edge s p q⟩)
    change (TopPair.Hom.fst Δ
      (TopPair.Hom.fst S (remainingStageSlice edge p q.val))).2 ∈ _
    rw [remainingStageDeterminantRegrouping_apply]
    exact h
  have hphase (q : range Q) :
      (1 : ℂ) * h₀.maslovPhase (hReal (pre q)) =
        hRef.maslovPhase (hT.isMaximalTotallyReal_prod (hReal (pre q))) := by
    simpa only [IsMaximalTotallyReal.maslovPhase_self, one_mul] using
      (IsMaximalTotallyReal.maslovPhase_prod hT h₀ hT (hReal (pre q))).symm
  have hw : complexLineSectionWinding f = complexLineSectionWinding sr :=
    complexLineSectionWinding_eq_of_lineCoreAlong hline f hf sr (fun _ ↦ rfl)
      hRef h₀
      (fun q ↦ (antidiagonalRiemannTangentPlane p).prod
        (factorPlane (F := RD → ℂ) (potentialSphereCoordinates RD) Q (pre q)))
      (fun q ↦ hT.isMaximalTotallyReal_prod (hReal (pre q)))
      (fun q ↦ factorPlane (F := RD → ℂ) (potentialSphereCoordinates RD) Q (pre q))
      (fun q ↦ hReal (pre q)) 1 one_ne_zero hphase hfR
      (fun q ↦ by
        change (sec q.val : ℂ) ∈ _
        rw [← hpre q]
        exact hray (pre q))
  have hn : complexLineSectionWinding f = complexLineSectionWinding (ρ ≫ S) := by
    exact complexLineSectionWinding_naturality (edgeCoordinates edge)
      (determinantSquareFibreEquiv C₀ C₁ (edgeCoordinates edge) a (edgeTangentRegrouping edge))
      (continuous_determinantSquareFibreEquiv C₀ C₁ (edgeCoordinates edge) a
        (edgeTangentRegrouping edge) (continuous_edgeTangentRegrouping edge)) (ρ ≫ S)
  have hd : mixedStageDiscMaslov G φ (some t)
      (TopPair.singularHomologyMap ρ Zₘ 2 b) = complexLineSectionWinding (ρ ≫ S) b := by
    change complexLineSectionWinding S (TopPair.singularHomologyMap ρ Zₘ 2 b) = _
    rw [← complexLineSectionWinding_comp S ρ, ModuleCat.comp_apply]
  rw [← hn, hw] at hd
  exact hd

end JainFirst.Pairwise.NativeCylindricalFactor
