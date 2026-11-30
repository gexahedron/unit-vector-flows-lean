module

public import JainFirst.SphereProductMaslovSections
public import JainFirst.MaslovDiscClassSigns
import all JainFirst.SphereProductMaslovSections
import all JainFirst.DeterminantSquareBundle
import all JainFirst.DeterminantSquareSection
import all JainFirst.TrineMaslovLoop
import all JainFirst.TrineRotatedDiscs
import all Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars

/-!
# Maslov evaluation on the rotated trine discs

The preferred tangent charts agree along each disc. A constant cyclic
permutation of their frames restores the factor order of the original loop.
The resulting normalized determinant coordinate is the trine Maslov phase.
-/

public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Filter Set TauCeti
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "V₃" => TrineComplexCoordinates
local notation "Iℝ" => 𝓘(ℝ, V₃)
local notation "Zₘ" => ModuleCat.of ℤ ℤ

local notation "D₂" => maslovDiskPair

private def trineCyclicEquiv : V₃ ≃ₗ[ℂ] V₃ :=
  (LinearEquiv.prodAssoc ℂ ℂ ℂ ℂ).symm.trans (LinearEquiv.prodComm ℂ (ℂ × ℂ) ℂ)

private theorem trineProdAssocSymm (v : V₃) :
    (LinearEquiv.prodAssoc ℂ ℂ ℂ ℂ).symm v = ((v.1, v.2.1), v.2.2) := rfl

private def trineDiscPermutation (i : Fin 3) : V₃ ≃ₗ[ℂ] V₃ :=
  if i = 0 then LinearEquiv.refl ℂ V₃ else if i = 1 then trineCyclicEquiv else trineCyclicEquiv.symm

private theorem trineDisc_coordinates (i : Fin 3) (z : (D₂).fst) :
    trineRiemannCoordinates (TopPair.Hom.fst (trineDiscPairMaps i) z) =
      rotatedTrineDisc i (diskComplexParameter z) := by
  rw [trineDiscPairMaps_fst_apply, trineRiemannCoordinates_apply]
  simp only [Homeomorph.symm_apply_apply]
  rfl

private theorem trineDisc_chartAt (i : Fin 3) (z w : ℂ) :
    chartAt V₃ (rotatedTrineDisc i z) = chartAt V₃ (rotatedTrineDisc i w) := by
  fin_cases i <;>
    simp [rotatedTrineDisc, Function.iterate_succ_apply', rotateTriple, trineDisc,
      OnePoint.chartAt_infty, OnePoint.chartAt_coe]

private theorem trineDisc_chart_symm (i : Fin 3) (z : ℂ) (v : V₃) :
    (chartAt V₃ (rotatedTrineDisc i z)).symm v =
      (rotateTriple^[i.val]) (trineComplexChartInverse ((trineDiscPermutation i).symm v)) := by
  fin_cases i <;>
    simp [rotatedTrineDisc, Function.iterate_succ_apply', rotateTriple, trineDisc,
      trineComplexChartInverse, trineDiscPermutation, trineCyclicEquiv,
      OnePoint.chartAt_infty, OnePoint.chartAt_coe,
      trineProdAssocSymm, OpenPartialHomeomorph.prod_symm]

private theorem trineDisc_chart_point (i : Fin 3) (z : ℂ) :
    (trineDiscPermutation i).symm (extChartAt Iℝ (rotatedTrineDisc i z) (rotatedTrineDisc i z)) =
      (0, trineDiscScale * z, -(trineDiscScale * z)) := by
  fin_cases i <;>
    simp [rotatedTrineDisc, Function.iterate_succ_apply', rotateTriple, trineDisc,
      trineDiscPermutation, trineCyclicEquiv, trineProdAssocSymm,
      OnePoint.chartAt_infty, OnePoint.chartAt_coe]

private def toRoundTrine (p : RiemannTrineProduct) : TrineProduct :=
  (OnePoint.homeomorphSphere p.1, OnePoint.homeomorphSphere p.2.1,
    OnePoint.homeomorphSphere p.2.2)

private theorem toRoundTrine_coordinates (p : TrineProduct) :
    toRoundTrine (trineRiemannCoordinates p) = p := by
  rw [trineRiemannCoordinates_apply]
  simp [toRoundTrine]

private theorem trineMoment_zero_of_rotated (i : Fin 3) (p : RiemannTrineProduct)
    (hp : trineMomentCoordinates (toRoundTrine ((rotateTriple^[i.val]) p)) = 0) :
    trineMomentCoordinates (toRoundTrine p) = 0 := by
  simp only [trineMomentCoordinates_eq_zero_iff, trineMoment_eq_zero_iff] at hp ⊢
  fin_cases i
  · exact hp
  · dsimp [rotateTriple, toRoundTrine, Function.iterate_succ_apply'] at hp ⊢
    rwa [show (OnePoint.homeomorphSphere p.1 : Vec3) +
      ((OnePoint.homeomorphSphere p.2.1 : Vec3) + (OnePoint.homeomorphSphere p.2.2 : Vec3)) =
      (OnePoint.homeomorphSphere p.2.2 : Vec3) +
        ((OnePoint.homeomorphSphere p.1 : Vec3) + (OnePoint.homeomorphSphere p.2.1 : Vec3)) by abel]
  · dsimp [rotateTriple, toRoundTrine, Function.iterate_succ_apply'] at hp ⊢
    rwa [show (OnePoint.homeomorphSphere p.1 : Vec3) +
      ((OnePoint.homeomorphSphere p.2.1 : Vec3) + (OnePoint.homeomorphSphere p.2.2 : Vec3)) =
      (OnePoint.homeomorphSphere p.2.1 : Vec3) +
        ((OnePoint.homeomorphSphere p.2.2 : Vec3) + (OnePoint.homeomorphSphere p.1 : Vec3)) by abel]

private theorem trineRiemannTangentPlane_disc (i : Fin 3) (t : I) (b : TrineLevel)
    (hb : trineRiemannCoordinates b.val = rotatedTrineDisc i (Circle.expLoop t : ℂ)) :
    trineRiemannTangentPlane b = (trineDiscMaslovLoop t).map
      ((trineDiscPermutation i : V₃ →ₗ[ℂ] V₃).restrictScalars ℝ) := by
  let g (y : TrineLevel) := trineRiemannCoordinates y.val
  let p := g b
  let A := (trineDiscPermutation i).symm.toContinuousLinearEquiv.restrictScalars ℝ
  let f := trineChartMoment ∘ A
  let χ := extChartAt Iℝ p
  have hχ (q : RiemannTrineProduct) : χ q = chartAt V₃ p q := by
    simp [χ]
  have hz : ∀ᶠ y in 𝓝 b, f (χ (g y)) = 0 := by
    have ho : (chartAt V₃ p).source ∈ 𝓝 p :=
      (chartAt V₃ p).open_source.mem_nhds (mem_chart_source V₃ p)
    filter_upwards [contMDiff_trineRiemannEmbedding.continuous.continuousAt.preimage_mem_nhds ho]
      with y hy
    have hleft : (chartAt V₃ p).symm (χ (g y)) = g y := by
      rw [hχ, (chartAt V₃ p).left_inv hy]
    change p = _ at hb
    rw [hb, trineDisc_chart_symm] at hleft
    apply (trineChartMoment_eq_zero_iff _).2
    apply trineMoment_zero_of_rotated i
    change trineMomentCoordinates (toRoundTrine ((rotateTriple^[i.val])
      (trineComplexChartInverse ((trineDiscPermutation i).symm (χ (g y)))))) = 0
    rw [hleft, toRoundTrine_coordinates]
    exact y.property
  have hle := range_mfderiv_le_ker_chart_function
    (contMDiff_trineRiemannEmbedding.mdifferentiableAt (by simp))
    ((differentiable_trineChartMoment.comp A.differentiable) (χ p)) hz
  have hker : (fderiv ℝ f (χ p)).ker = (trineDiscMaslovLoop t).map
      ((trineDiscPermutation i : V₃ →ₗ[ℂ] V₃).restrictScalars ℝ) := by
    have hpoint : A (χ p) = (0, trineDiscScale * (Circle.expLoop t : ℂ),
        -(trineDiscScale * (Circle.expLoop t : ℂ))) := by
      change (trineDiscPermutation i).symm (extChartAt Iℝ p p) = _
      change p = _ at hb
      rw [hb, trineDisc_chart_point]
    change (fderiv ℝ (trineChartMoment ∘ A) (χ p)).ker = _
    rw [fderiv_comp _ (differentiable_trineChartMoment _) A.differentiable.differentiableAt,
      A.fderiv, hpoint, trineDiscMaslovLoop_apply]
    ext v
    constructor
    · intro hv
      refine ⟨A v, hv, ?_⟩
      exact (trineDiscPermutation i).apply_symm_apply v
    · rintro ⟨u, hu, rfl⟩
      change fderiv ℝ trineChartMoment _ (A (trineDiscPermutation i u)) = 0
      rw [show A (trineDiscPermutation i u) = u from (trineDiscPermutation i).symm_apply_apply u]
      exact hu
  rw [hker] at hle
  apply Submodule.eq_of_le_of_finrank_eq hle
  change Module.finrank ℝ (trineRiemannTangentPlane b) = _
  exact (trineRiemannTangentPlane_isComplexRealForm b).finrank_eq_finrank_complex.trans
    (((trineDiscMaslovLoop.isMaximalTotallyReal t).map_linearEquiv
      (trineDiscPermutation i)).finrank_eq_finrank_complex).symm

private def trineDiskFrame (i : Fin 3) : C((D₂).fst, trineDeterminantSquareCore.TotalSpace) := by
  let u := (TopPair.Hom.fst (trineDiscPairMaps i)).hom
  let C := trineDeterminantSquareCore
  let c := LinearMap.det (trineDiscPermutation i : V₃ →ₗ[ℂ] V₃) ^ 2
  let z₀ : TopCat.disk.{0} 2 := ⟨⟨0, by simp⟩⟩
  let j := C.indexAt (u z₀)
  have hj (z : (D₂).fst) : C.indexAt (u z) = j := by
    apply Subtype.ext
    change chartAt V₃ (trineRiemannCoordinates (u z)) = chartAt V₃ (trineRiemannCoordinates (u z₀))
    exact (congrArg (chartAt V₃) (trineDisc_coordinates i z)).trans
      ((trineDisc_chartAt i _ _).trans (congrArg (chartAt V₃) (trineDisc_coordinates i z₀)).symm)
  have hmem (z : (D₂).fst) : u z ∈ C.baseSet j := hj z ▸ C.mem_baseSet_at (u z)
  refine ⟨fun z => ⟨u z, c⟩, continuousOn_univ.mp ?_⟩
  apply (continuousOn_core_mk_coordChange C u (a := fun _ => c)
    continuousOn_const (fun z _ => hmem z)).congr
  intro z _
  change (⟨u z, c⟩ : C.TotalSpace) =
    ⟨u z, C.coordChange j (C.indexAt (u z)) (u z) c⟩
  rw [hj, C.coordChange_self j (u z) (hmem z)]

private theorem trineDiskFrame_nonzero (i : Fin 3) (z : (D₂).fst) :
    (trineDiskFrame i z).2 ≠ 0 := by
  change LinearMap.det (trineDiscPermutation i : V₃ →ₗ[ℂ] V₃) ^ 2 ≠ 0
  rw [← LinearEquiv.coe_det]
  exact pow_ne_zero _ (LinearEquiv.det (trineDiscPermutation i)).ne_zero

/-- In the extending trine disk frame the normalized boundary coordinate is the Maslov phase
of the explicit loop. -/
theorem trineRelativeMaslov_discCoordinates (i : Fin 3) :
    ∃ (f : D₂ ⟶ complexPuncturedPair) (v : C((D₂).fst, trineDeterminantSquareCore.TotalSpace))
      (hv : ∀ z, (v z).2 ≠ 0),
      trineDiscPairMaps i ≫ trineDeterminantSquareSection = scaleFramePairMap f v hv ∧
      (∀ t : I, (puncturedComplexDirection (TopPair.Hom.snd f (maslovDiskBoundaryPoint t)) : ℂ) =
        trineDeterminantReference.maslovPhase (trineDiscMaslovLoop.isMaximalTotallyReal t)) ∧
      trineRelativeMaslov (TopPair.singularHomologyMap (trineDiscPairMaps i) Zₘ 2
        complexOrientedDiskClass) = trineDiscMaslovLoop.maslovIndex := by
  let u := trineDiscPairMaps i
  have hproj (z : (D₂).fst) : (TopPair.Hom.fst (u ≫ trineDeterminantSquareSection) z).proj =
      (trineDiskFrame i z).proj := by
    change (TopPair.Hom.fst trineDeterminantSquareSection (TopPair.Hom.fst u z)).proj =
      TopPair.Hom.fst u z
    exact trineDeterminantSquareSection_proj _
  have hphase (t : I) : let z := (D₂).map (maslovDiskBoundaryPoint t)
      @Div.div ℂ inferInstance (TopPair.Hom.fst (u ≫ trineDeterminantSquareSection) z).2
        (trineDiskFrame i z).2 ∈ determinantSquareRay trineDeterminantReference
          (trineDiscMaslovLoop.isMaximalTotallyReal t) := by
    let w := maslovDiskBoundaryPoint t
    let b : TrineLevel := TopPair.Hom.snd u w
    have hb : b.val = TopPair.Hom.fst u ((D₂).map w) := TopPair.Hom.w_apply u w
    have he : trineRiemannCoordinates b.val = rotatedTrineDisc i (Circle.expLoop t : ℂ) := by
      rw [hb, trineDisc_coordinates, diskComplexParameter_maslovDiskBoundaryPoint]
    change @Div.div ℂ inferInstance
      (TopPair.Hom.fst trineDeterminantSquareSection (TopPair.Hom.fst u ((D₂).map w))).2
      (LinearMap.det (trineDiscPermutation i : V₃ →ₗ[ℂ] V₃) ^ 2) ∈ _
    rw [← hb]
    exact div_detSq_mem_determinantSquareRay trineDeterminantReference
      (trineDiscMaslovLoop.isMaximalTotallyReal t) (trineRiemannTangentPlane_isComplexRealForm b)
      (trineDiscPermutation i) (trineRiemannTangentPlane_disc i t b he).symm
      (trineDeterminantSquareSection_ray b)
  obtain ⟨f, hf, hdir, hwind⟩ := determinantSquareSection_diskCoordinates
    (C := trineDeterminantSquareCore) trineDeterminantSquareSection u
    (trineDiskFrame i) (trineDiskFrame_nonzero i) hproj
    trineDiscMaslovLoop trineDeterminantReference hphase
  exact ⟨f, trineDiskFrame i, trineDiskFrame_nonzero i, hf, hdir, hwind⟩

/-- The signed trine intersection basis has Maslov index two in each coordinate. -/
theorem trineRelativeMaslov_diagonalBasis (i : Fin 3) :
    trineRelativeMaslov (trineDiagonalBasis i) = 2 := by
  obtain ⟨_, _, _, _, _, h⟩ := trineRelativeMaslov_discCoordinates i
  rw [trineDiagonalBasis_eq_complexOrientedDiscClass, h, maslovIndex_trineDiscMaslovLoop]

end JainFirst
