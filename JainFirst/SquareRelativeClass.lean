module

public import JainFirst.SquareThomLift
public import JainFirst.SquareBoundaryExtension
public import TauCeti.Algebra.Homology.ModuleCat.Basic
import all TauCeti.AlgebraicTopology.Singular.Relative
import all JainFirst.Floer.StripClassCore
import all JainFirst.StripRelativeClassSquareCore

/-!
# The actual relative class of the oriented square

The square is the lower triangle minus the upper triangle. Its relative
class is taken against its full boundary, and its connecting class is the
literal lower-minus-upper-plus-right-minus-left boundary cycle.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex TauCeti
open JainFirst.Floer
open scoped unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "Cᵣ" P => TopPair.singularChainComplex P Zₘ
local notation "Square" => I × I

/-- The unit square relative to all four edges. -/
abbrev squareBoundaryPair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of Square) unitSquareBoundary

/-- A horizontal edge with its actual lift to the full boundary. -/
def squareBoundaryHorizontal (t : I) (ht : t = 0 ∨ t = 1) : C(I, squareBoundaryPair.snd) :=
  ⟨fun s ↦ ⟨(s, t), Or.inr (Or.inr ht)⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩

/-- A vertical edge with its actual lift to the full boundary. -/
def squareBoundaryVertical (s : I) (hs : s = 0 ∨ s = 1) : C(I, squareBoundaryPair.snd) :=
  ⟨fun t ↦ ⟨(s, t), hs.elim Or.inl (fun h ↦ Or.inr (Or.inl h))⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩

/-- The signed boundary of the positively oriented square. -/
def squareFullBoundaryChain : (Cₛ squareBoundaryPair.snd).X 1 :=
  squareSimplexChain ((squareBoundaryHorizontal 0 (Or.inl rfl)).comp orientedEdge) -
    squareSimplexChain ((squareBoundaryHorizontal 1 (Or.inr rfl)).comp orientedEdge) +
    (squareSimplexChain ((squareBoundaryVertical 1 (Or.inr rfl)).comp orientedEdge) -
      squareSimplexChain ((squareBoundaryVertical 0 (Or.inl rfl)).comp orientedEdge))

/-- The actual two triangles of the identity square. -/
def orientedSquareChain : (Cₛ squareBoundaryPair.fst).X 2 :=
  squareTwoChain (ContinuousMap.id Square)

theorem orientedSquareChain_boundary :
    (Cₛ squareBoundaryPair.fst).d 2 1 orientedSquareChain =
      (SSet.chainComplexMap (TopCat.toSSet.map squareBoundaryPair.map) Zₘ).f 1
        squareFullBoundaryChain := by
  rw [orientedSquareChain, squareTwoChain_boundary, squareFullBoundaryChain,
    map_add, map_sub, map_sub, chainComplexMap_squareSimplexChain,
    chainComplexMap_squareSimplexChain, chainComplexMap_squareSimplexChain,
    chainComplexMap_squareSimplexChain]
  rfl

section RelativeChains

variable (P : TopPair.{0})

/-- The image in relative chains of a chain with a specified subspace
boundary is a cycle. -/
theorem relativeChain_cycle (c : (Cₛ P.fst).X 2) (l : (Cₛ P.snd).X 1)
    (h : (Cₛ P.fst).d 2 1 c =
      (SSet.chainComplexMap (TopCat.toSSet.map P.map) Zₘ).f 1 l) :
    (Cᵣ P).d 2 1 ((P.singularChainComplexπ Zₘ).f 2 c) = 0 := by
  have hc := ConcreteCategory.congr_hom ((P.singularChainComplexπ Zₘ).comm 2 1) c
  change (Cᵣ P).d 2 1 ((P.singularChainComplexπ Zₘ).f 2 c) =
    (P.singularChainComplexπ Zₘ).f 1 ((Cₛ P.fst).d 2 1 c) at hc
  rw [hc, h]
  have hz := congrArg (fun f ↦ f.f 1) (P.singularChainComplexShortComplex Zₘ).zero
  exact ConcreteCategory.congr_hom hz l

/-- The specified subspace boundary of a two-chain is itself a cycle. -/
theorem relativeBoundary_cycle (c : (Cₛ P.fst).X 2) (l : (Cₛ P.snd).X 1)
    (h : (Cₛ P.fst).d 2 1 c =
      (SSet.chainComplexMap (TopCat.toSSet.map P.map) Zₘ).f 1 l) :
    (Cₛ P.snd).d 1 0 l = 0 := by
  let i := SSet.chainComplexMap (TopCat.toSSet.map P.map) Zₘ
  have hm : Mono (i.f 0) :=
    ((shortExact_iff_degreewise_shortExact _).mp
      (P.shortExact_singularChainComplexShortComplex Zₘ) 0).mono_f
  apply (ModuleCat.mono_iff_injective (i.f 0)).mp hm
  have hi := ConcreteCategory.congr_hom (i.comm 1 0) l
  change (Cₛ P.fst).d 1 0 (i.f 1 l) = i.f 0 ((Cₛ P.snd).d 1 0 l) at hi
  rw [← h, (Cₛ P.fst).d_comp_d_apply] at hi
  rw [← hi, map_zero]

/-- The relative homology class of a literal chain with its specified
subspace boundary. -/
def relativeClassOfChainBoundary (c : (Cₛ P.fst).X 2) (l : (Cₛ P.snd).X 1)
    (h : (Cₛ P.fst).d 2 1 c =
      (SSet.chainComplexMap (TopCat.toSSet.map P.map) Zₘ).f 1 l) :
    ↥(P.singularHomology Zₘ 2) :=
  (Cᵣ P).homologyπ 2 ((Cᵣ P).moduleCatCyclesMk
    ((P.singularChainComplexπ Zₘ).f 2 c) 1 (by simp) (relativeChain_cycle P c l h))

theorem relativeClassOfChainBoundary_rep (c : (Cₛ P.fst).X 2) (l : (Cₛ P.snd).X 1)
    (h : (Cₛ P.fst).d 2 1 c =
      (SSet.chainComplexMap (TopCat.toSSet.map P.map) Zₘ).f 1 l) :
    (Cᵣ P).homologyι 2 (relativeClassOfChainBoundary P c l h) =
      (Cᵣ P).pOpcycles 2 ((P.singularChainComplexπ Zₘ).f 2 c) := by
  rw [relativeClassOfChainBoundary, ← ModuleCat.comp_apply, homology_π_ι,
    ModuleCat.comp_apply, iCycles_moduleCatCyclesMk]

/-- The connecting map is computed on the actual specified boundary chain. -/
theorem connecting_relativeClassOfChainBoundary (c : (Cₛ P.fst).X 2) (l : (Cₛ P.snd).X 1)
    (h : (Cₛ P.fst).d 2 1 c =
      (SSet.chainComplexMap (TopCat.toSSet.map P.map) Zₘ).f 1 l) :
    (P.singularHomologyδ Zₘ 2 1).hom (relativeClassOfChainBoundary P c l h) =
      (Cₛ P.snd).homologyπ 1
        ((Cₛ P.snd).moduleCatCyclesMk l 0 (by simp) (relativeBoundary_cycle P c l h)) := by
  apply (P.shortExact_singularChainComplexShortComplex Zₘ).moduleCat_δ_homologyπ
    2 1 rfl _ c
  · rw [iCycles_moduleCatCyclesMk]
    rfl
  · change (SSet.chainComplexMap (TopCat.toSSet.map P.map) Zₘ).f 1
      ((Cₛ P.snd).iCycles 1 ((Cₛ P.snd).moduleCatCyclesMk l 0 (by simp)
        (relativeBoundary_cycle P c l h))) = (Cₛ P.fst).d 2 1 c
    rw [iCycles_moduleCatCyclesMk]
    exact h.symm

end RelativeChains

/-- The literal signed boundary regarded as a singular cycle. -/
def orientedSquareBoundaryCycle : (Cₛ squareBoundaryPair.snd).cycles 1 :=
  (Cₛ squareBoundaryPair.snd).moduleCatCyclesMk squareFullBoundaryChain 0 (by simp)
    (relativeBoundary_cycle squareBoundaryPair orientedSquareChain
      squareFullBoundaryChain orientedSquareChain_boundary)

/-- The homology class of the literal signed boundary cycle. -/
def orientedSquareBoundaryClass : (Cₛ squareBoundaryPair.snd).homology 1 :=
  (Cₛ squareBoundaryPair.snd).homologyπ 1 orientedSquareBoundaryCycle

theorem orientedSquareBoundaryCycle_chain :
    (Cₛ squareBoundaryPair.snd).iCycles 1 orientedSquareBoundaryCycle =
      squareFullBoundaryChain :=
  by rw [orientedSquareBoundaryCycle, iCycles_moduleCatCyclesMk]

/-- The square's actual relative fundamental class, with its ordered real
coordinate orientation. -/
def orientedSquareRelativeClass : ↥(squareBoundaryPair.singularHomology Zₘ 2) :=
  relativeClassOfChainBoundary squareBoundaryPair orientedSquareChain
    squareFullBoundaryChain orientedSquareChain_boundary

/-- Its connecting class is the literal signed four-edge class. -/
theorem connecting_orientedSquareRelativeClass :
    (squareBoundaryPair.singularHomologyδ Zₘ 2 1).hom orientedSquareRelativeClass =
      orientedSquareBoundaryClass :=
  connecting_relativeClassOfChainBoundary squareBoundaryPair orientedSquareChain
    squareFullBoundaryChain orientedSquareChain_boundary

/-- Mapping the relative square class gives exactly the two mapped triangles
in the ambient relative chain quotient. -/
theorem map_orientedSquareRelativeClass_rep {P : TopPair.{0}} (f : squareBoundaryPair ⟶ P) :
    (Cᵣ P).homologyι 2
        (TopPair.singularHomologyMap f Zₘ 2 orientedSquareRelativeClass) =
      (Cᵣ P).pOpcycles 2 ((P.singularChainComplexπ Zₘ).f 2
        (squareTwoChain (TopPair.Hom.fst f).hom)) := by
  change (Cᵣ P).homologyι 2
    (homologyMap (TopPair.singularChainComplexMap f Zₘ) 2 orientedSquareRelativeClass) = _
  rw [← ModuleCat.comp_apply, homologyι_naturality, ModuleCat.comp_apply,
    orientedSquareRelativeClass, relativeClassOfChainBoundary_rep,
    ← ModuleCat.comp_apply, p_opcyclesMap, ModuleCat.comp_apply]
  have hn := congrArg (fun k ↦ k.f 2) (TopPair.singularChainComplexπ_pair_naturality f Zₘ)
  have he := ConcreteCategory.congr_hom hn orientedSquareChain
  change (P.singularChainComplexπ Zₘ).f 2
      ((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f)) Zₘ).f 2
        orientedSquareChain) =
    (TopPair.singularChainComplexMap f Zₘ).f 2
      ((squareBoundaryPair.singularChainComplexπ Zₘ).f 2 orientedSquareChain) at he
  rw [← he, orientedSquareChain, map_squareTwoChain]
  rfl

end JainFirst
