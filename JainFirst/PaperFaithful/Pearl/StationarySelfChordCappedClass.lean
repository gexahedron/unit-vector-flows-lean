module

public import JainFirst.PaperFaithful.Pearl.SelfBraneSquareCanonicalCap
public import JainFirst.StripPrismSubdivision
import all JainFirst.PaperFaithful.Pearl.SelfBraneSquareCanonicalCap
import all JainFirst.PaperFaithful.Pearl.SelfChordReferenceCaps
import all JainFirst.StripRelativeClassSquare
import all JainFirst.StripPrismSubdivision
import all Mathlib.CategoryTheory.Limits.HasLimits
import all Mathlib.Geometry.Convex.ConvexSpace.Topology
import all TauCeti.AlgebraicTopology.Singular.Relative
import all TauCeti.Topology.Category.TopPair

/-! The stationary factor has zero ordinary capped class. The proof
exhibits integral three-simplices before coefficient specialization. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex Set TauCeti
open scoped unitInterval

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

attribute [local instance] JainFirst.StripPrism.moduleConvexSpace

open JainFirst.StripPrism

variable {M ι : Type} [TopologicalSpace M]

local notation "Interval" => ChordInterval
local notation "Square" => (Interval × Interval)
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" Y => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of Y)) Zₘ

private def extendedChord (γ : C(Interval,M)) : C(ℝ,M) :=
  γ.comp ⟨chordParameter,continuous_projIcc⟩

variable (γ : C(Interval,M))

private theorem stationaryLowerTriangle :
    affineSimplex (extendedChord γ) ![(0 : ℝ),0,1] =
      (γ.comp ContinuousMap.snd).comp squareLowerTriangle := by
  apply ContinuousMap.ext
  intro z
  have h : (StdSimplex.affineMapMk ![(0 : ℝ),0,1] z : ℝ) = z.weights 2 := by
    simp [StdSimplex.affineMapMk_apply_eq_sum_of_fintype,Fin.sum_univ_three]
  change γ (chordParameter (StdSimplex.affineMapMk ![(0 : ℝ),0,1] z)) =
    γ (squareLowerTriangle z).2
  rw [h]
  change γ (chordParameter ((squareLowerTriangle z).2 : ℝ)) = _
  rw [chordParameter,projIcc_val]

private theorem stationaryUpperTriangle :
    affineSimplex (extendedChord γ) ![(0 : ℝ),1,1] =
      (γ.comp ContinuousMap.snd).comp squareUpperTriangle := by
  apply ContinuousMap.ext
  intro z
  have h : (StdSimplex.affineMapMk ![(0 : ℝ),1,1] z : ℝ) = 1 - z.weights 0 := by
    rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype,Fin.sum_univ_three]
    change z.weights 0 * 0 + z.weights 1 * 1 + z.weights 2 * 1 = _
    linarith [z.total_fin_three]
  change γ (chordParameter (StdSimplex.affineMapMk ![(0 : ℝ),1,1] z)) =
    γ (squareUpperTriangle z).2
  rw [h]
  change γ (chordParameter ((squareUpperTriangle z).2 : ℝ)) = _
  rw [chordParameter,projIcc_val]

private theorem stationaryEndpointTriangle (t : Interval) :
    affineSimplex (extendedChord γ) ![(t : ℝ),(t : ℝ),(t : ℝ)] =
      ContinuousMap.const _ (γ t) := by
  apply ContinuousMap.ext
  intro z
  have h : (StdSimplex.affineMapMk ![(t : ℝ),(t : ℝ),(t : ℝ)] z : ℝ) = (t : ℝ) := by
    rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype,Fin.sum_univ_three]
    change z.weights 0 * (t : ℝ) + z.weights 1 * (t : ℝ) + z.weights 2 * (t : ℝ) = _
    linear_combination (t : ℝ) * z.total_fin_three
  change γ (chordParameter (StdSimplex.affineMapMk ![(t : ℝ),(t : ℝ),(t : ℝ)] z)) = γ t
  rw [h,chordParameter,projIcc_val]

private def stationaryFillerChain : (Cₛ M).X 3 :=
  affineChain (extendedChord γ) ![(0 : ℝ),0,0,1] +
    affineChain (extendedChord γ) ![(0 : ℝ),1,1,1]

private theorem d_stationaryFillerChain :
    (Cₛ M).d 3 2 (stationaryFillerChain γ) =
      selfSquareChain (γ.comp ContinuousMap.snd) -
        affineChain (extendedChord γ) ![(0 : ℝ),0,0] +
          affineChain (extendedChord γ) ![(1 : ℝ),1,1] := by
  unfold stationaryFillerChain
  rw [map_add,d_affineChain_three,d_affineChain_three]
  simp only [affineChain,stationaryLowerTriangle,stationaryUpperTriangle,selfSquareChain]
  abel

variable (L : ι → Set M) (j : ι)

local notation "Pair" => TopPair.ofSubset (X := TopCat.of M) (L j)
local notation "quotientMap" => TopPair.singularChainComplexπ (Pair) Zₘ

private theorem quotient_stationaryEndpointChain_zero (t : Interval) (ht : γ t ∈ L j) :
    (quotientMap).f 2 (affineChain (extendedChord γ) ![(t : ℝ),(t : ℝ),(t : ℝ)]) = 0 := by
  rw [affineChain,stationaryEndpointTriangle]
  let g : C(StdSimplex ℝ (Fin 3),L j) := ContinuousMap.const _ ⟨γ t,ht⟩
  have hmap : (SSet.chainComplexMap (TopCat.toSSet.map (Pair).map) Zₘ).f 2
      (squareSimplexChain g) = squareSimplexChain (X := TopCat.of M) (ContinuousMap.const _ (γ t)) := by
    rw [chainComplexMap_squareSimplexChain]
    rfl
  rw [← hmap]
  have hcomp := TopPair.chainComplexMap_comp_singularChainComplexπ (Pair) Zₘ
  have hz := congrArg
    (fun F : (Cₛ (L j)) ⟶ (Pair).singularChainComplex Zₘ ↦ F.f 2 (squareSimplexChain g)) hcomp
  exact hz

variable {h₀ : γ 0 ∈ L j} {h₁ : γ 1 ∈ L j}
  (r : SelfChordReferenceCap (L j) γ h₀ h₁)

/-- The same chosen cap appears at both ends of a stationary factor.
Its canonical ordinary relative class is zero for the actual chord. -/
theorem selfBraneSquareCappedRelativeClass_stationary
    (f : C(Square,M)) (hLower : ∀ s : Interval, f (s,0) ∈ L j)
    (hUpper : ∀ s : Interval, f (s,1) ∈ L j)
    (hOut : ∀ t : Interval, f (0,t) = γ t) (hIn : ∀ t : Interval, f (1,t) = γ t)
    (hStat : ∀ z : Square, f z = γ z.2) :
    selfBraneSquareCappedRelativeClass L j f hLower hUpper r r hOut hIn = 0 := by
  have hf : f = γ.comp ContinuousMap.snd := ContinuousMap.ext hStat
  obtain ⟨z,hz,hclass⟩ := selfBraneSquareCappedRelativeClass_rep L j f hLower hUpper r r hOut hIn
  rw [← hclass]
  apply (((Pair).singularChainComplex Zₘ).moduleCat_homologyπ_eq_zero_iff (m := 3) (by simp) z).2
  refine ⟨(quotientMap).f 3 (stationaryFillerChain γ),?_⟩
  apply moduleCat_iCycles_injective
  rw [moduleCat_iCycles_toCycles_apply,hz]
  have hc : selfBraneCappedAmbientChain L j f r r = selfSquareChain (γ.comp ContinuousMap.snd) := by
    rw [hf]
    unfold selfBraneCappedAmbientChain
    abel
  have hComm : ((Pair).singularChainComplex Zₘ).d 3 2 ((quotientMap).f 3 (stationaryFillerChain γ)) =
      (quotientMap).f 2 ((Cₛ M).d 3 2 (stationaryFillerChain γ)) := by
    have hf := congrArg
      (fun F : (Cₛ M).X 3 ⟶ ((Pair).singularChainComplex Zₘ).X 2 ↦ F (stationaryFillerChain γ))
      ((quotientMap).comm 3 2)
    exact hf
  rw [hc,hComm,d_stationaryFillerChain,map_add,map_sub]
  have hLo := quotient_stationaryEndpointChain_zero γ L j 0 h₀
  have hHi := quotient_stationaryEndpointChain_zero γ L j 1 h₁
  change (quotientMap).f 2 (affineChain (extendedChord γ) ![(0 : ℝ),0,0]) = 0 at hLo
  change (quotientMap).f 2 (affineChain (extendedChord γ) ![(1 : ℝ),1,1]) = 0 at hHi
  rw [hLo,hHi,sub_zero,add_zero]

end JainFirst.Floer
