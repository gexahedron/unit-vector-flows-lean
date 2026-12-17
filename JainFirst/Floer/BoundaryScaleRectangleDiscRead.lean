module

public import JainFirst.Floer.PolygonClassOrientation
public import JainFirst.Floer.SignedSquareClassCore
import all JainFirst.DiscAreaClassSource
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.StripClassCore
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The oriented square of a finite cap reads an ordinary disc class

The forward real edge is compared to the polar boundary by its actual
boundary homotopy. The resulting difference of ambient two-chains bounds
in the standard disc and its boundary corrections are killed in the
relative complex. Pushing that literal chain identity along the actual
labelled disc gives the signed polygon class, including its sign.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Metric Set TauCeti
  TauCeti.HurewiczOne
open scoped ContDiff Manifold

namespace JainFirst.Floer

open DiscAreaComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

local notation "CI" => ChordInterval
local notation "SQ" => CI × CI
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X:max => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "𝔐" g:max => SSet.chainComplexMap (TopCat.toSSet.map g) Zₘ
local notation "D₂" => TopCat.disk 2
local notation "B₁" => TopCat.diskBoundary 2
local notation "DP" => diskBoundaryPair 2

private def rectChain {X : TopCat.{0}} (F : C(SQ,X)) : (Cₛ X).X 2 :=
  squareSimplexChain (F.comp lowerTriangle) - squareSimplexChain (F.comp upperTriangle)

private def rectEdge {X : TopCat.{0}} (F : C(SQ,X)) (t : CI) :
    C(Convexity.StdSimplex ℝ (Fin 2),X) :=
  F.comp (squareHorizontalEdge t)

private theorem d_rectChain {X : TopCat.{0}} (F : C(SQ,X))
    (hEnds : ∀ t, F (0,t) = F (1,t)) :
    (Cₛ X).d 2 1 (rectChain F) =
      squareSimplexChain (rectEdge F 0) - squareSimplexChain (rectEdge F 1) := by
  have he : signedSquareEnd F 1 = signedSquareEnd F 0 := by
    ext t
    exact (hEnds t).symm
  have h := square_ambient_boundary F
  change (Cₛ X).d 2 1 (rectChain F) =
    squareSimplexChain (rectEdge F 0) - squareSimplexChain (rectEdge F 1) +
      (squareSimplexChain ((signedSquareEnd F 1).comp orientedEdge) -
        squareSimplexChain ((signedSquareEnd F 0).comp orientedEdge)) at h
  rw [he, sub_self, add_zero] at h
  exact h

private theorem map_rectChain {X Y : TopCat.{0}} (g : X ⟶ Y) (F : C(SQ,X)) :
    (𝔐 g).f 2 (rectChain F) = rectChain (g.hom.comp F) := by
  rw [rectChain, rectChain, map_sub, chainComplexMap_squareSimplexChain,
    chainComplexMap_squareSimplexChain, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]

private theorem rectangle_source_bounds (A : C(SQ,D₂)) (B : C(SQ,B₁)) (p : B₁)
    (hBot : ∀ s, A (s,0) = TopCat.diskBoundaryInclusion 2 (B (s,0)))
    (hTop : ∀ s, A (s,1) = TopCat.diskBoundaryInclusion 2 p)
    (hAEnds : ∀ t, A (0,t) = A (1,t))
    (hBEnds : ∀ t, B (0,t) = B (1,t))
    (hBTop : ∀ s, B (s,1) = sourceBoundaryLoop s) :
    ∃ c : ((DP).singularChainComplex Zₘ).X 3,
      ((DP).singularChainComplexπ Zₘ).f 2 (rectChain A - sourceChain) =
        ((DP).singularChainComplex Zₘ).d 3 2 c := by
  let i := TopCat.diskBoundaryInclusion.{0} 2
  let j := 𝔐 i
  let Q := TopPair.toSSetPair.obj DP
  let π := (DP).singularChainComplexπ Zₘ
  let e (n : ℕ) : (Cₛ D₂).X n :=
    squareSimplexChain (ContinuousMap.const _ (i p))
  let circuit : (Cₛ B₁).X 1 :=
    squareSimplexChain (sourceBoundaryLoop.toContinuousMap.comp (simplexWeight 1))
  have hs : (Cₛ D₂).d 2 1 sourceChain = j.f 1 circuit := by
    simpa only [j, i, circuit, boundary_pathChain] using d_sourceChain
  have hB : (Cₛ B₁).d 2 1 (rectChain B) =
      squareSimplexChain (rectEdge B 0) - circuit := by
    rw [d_rectChain _ hBEnds]
    congr 1
    apply congrArg (squareSimplexChain (X := B₁) (n := 1))
    ext z
    exact hBTop _
  have hA : (Cₛ D₂).d 2 1 (rectChain A) =
      j.f 1 (squareSimplexChain (rectEdge B 0)) - e 1 := by
    rw [d_rectChain _ hAEnds, show j.f 1 (squareSimplexChain (rectEdge B 0)) =
      squareSimplexChain (i.hom.comp (rectEdge B 0)) from chainComplexMap_squareSimplexChain _ _]
    congr 1
    · apply congrArg (squareSimplexChain (X := D₂) (n := 1))
      ext z
      exact hBot _
    · apply congrArg (squareSimplexChain (X := D₂) (n := 1))
      ext z
      exact hTop _
  let dif := rectChain A + e 2 - j.f 2 (rectChain B) - sourceChain
  have hdif : (Cₛ D₂).d 2 1 dif = 0 := by
    have hc : (Cₛ D₂).d 2 1 (e 2) = e 1 := d_constantTriangle (i p)
    unfold dif
    rw [map_sub, map_sub, map_add, hA, hc, Hom.comm_apply, hB, map_sub, hs]
    change j.f 1 (squareSimplexChain (rectEdge B 0)) - e 1 + e 1 -
      (j.f 1 (squareSimplexChain (rectEdge B 0)) - j.f 1 circuit) -
      j.f 1 circuit = 0
    abel
  have hExact : (Cₛ D₂).ExactAt 2 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact isZero_singularHomologyFunctor_of_contractibleSpace Zₘ D₂ (by decide : 2 ≠ 0)
  rw [(Cₛ D₂).exactAt_iff_range_eq_ker (i := 3) (j := 2) (k := 1)
    (ComplexShape.prev_eq' (ComplexShape.down ℕ) (show (ComplexShape.down ℕ).Rel 3 2 from rfl))
    (ComplexShape.next_eq' (ComplexShape.down ℕ) (show (ComplexShape.down ℕ).Rel 2 1 from rfl))] at hExact
  have hdif' : dif ∈ LinearMap.ker ((Cₛ D₂).d 2 1).hom := hdif
  rw [← hExact] at hdif'
  obtain ⟨c, hc⟩ := hdif'
  have hz (x : (Cₛ B₁).X 2) : π.f 2 (j.f 2 x) = 0 := by
    change π.f 2 ((SSet.chainComplexMap Q.hom Zₘ).f 2 x) = 0
    erw [← ModuleCat.comp_apply, SSetPair.chainComplex_condition_f]
    rfl
  have he : π.f 2 (e 2) = 0 :=
    (congrArg (π.f 2) (chainComplexMap_squareSimplexChain i (ContinuousMap.const _ p))).symm.trans (hz _)
  have hc' := congrArg (π.f 2) hc
  change π.f 2 ((Cₛ D₂).d 3 2 c) = π.f 2 dif at hc'
  erw [← Hom.comm_apply] at hc'
  refine ⟨π.f 3 c, ?_⟩
  rw [hc', show π.f 2 dif = π.f 2 (rectChain A - sourceChain) by
    simp only [dif, map_sub, map_add, hz, he, add_zero, sub_zero]]

private theorem rectangle_source_represents (A : C(SQ,D₂)) (B : C(SQ,B₁)) (p : B₁)
    (hBot : ∀ s, A (s,0) = TopCat.diskBoundaryInclusion 2 (B (s,0)))
    (hTop : ∀ s, A (s,1) = TopCat.diskBoundaryInclusion 2 p)
    (hAEnds : ∀ t, A (0,t) = A (1,t))
    (hBEnds : ∀ t, B (0,t) = B (1,t))
    (hBTop : ∀ s, B (s,1) = sourceBoundaryLoop s) :
    ∃ z : ((DP).singularChainComplex Zₘ).cycles 2,
      ((DP).singularChainComplex Zₘ).iCycles 2 z = ((DP).singularChainComplexπ Zₘ).f 2 (rectChain A) ∧
      ((DP).singularChainComplex Zₘ).homologyπ 2 z = complexOrientedDiskClass := by
  let C := (DP).singularChainComplex Zₘ
  let π := (DP).singularChainComplexπ Zₘ
  obtain ⟨b,hb⟩ := rectangle_source_bounds A B p hBot hTop hAEnds hBEnds hBTop
  obtain ⟨y,hy,hyClass⟩ := sourceChain_represents
  have hc : C.d 2 1 (π.f 2 (rectChain A)) = 0 := by
    have h := congrArg (C.d 2 1) hb
    erw [map_sub, map_sub, d_comp_d_apply, ← hy, iCycles_d_apply, sub_zero] at h
    exact h
  let z := C.moduleCatCyclesMk (π.f 2 (rectChain A)) 1 (by simp) hc
  have hz : C.iCycles 2 z = π.f 2 (rectChain A) := iCycles_moduleCatCyclesMk ..
  refine ⟨z,hz,?_⟩
  rw [← hyClass]
  apply (C.moduleCat_homologyπ_eq_iff (n := 2) (m := 3) (by simp) z y).mpr
  refine ⟨b,?_⟩
  rw [hz,hy,← map_sub]
  exact hb.symm

variable {Y O : Type} [TopologicalSpace Y]

/-- Orient an actual capped square by a boundary homotopy in the source
disc, then push it into the native integral labelled polygon complex. -/
theorem signedSquareClass_of_oriented_disc_rectangle (L : O → Set Y) (a : O)
    (d : DP ⟶ TopPair.ofSubset (X := TopCat.of Y) (L a))
    (A : C(SQ,D₂)) (B : C(SQ,B₁)) (p : B₁)
    (hBot : ∀ s, A (s,0) = TopCat.diskBoundaryInclusion 2 (B (s,0)))
    (hTop : ∀ s, A (s,1) = TopCat.diskBoundaryInclusion 2 p)
    (hAEnds : ∀ t, A (0,t) = A (1,t))
    (hBEnds : ∀ t, B (0,t) = B (1,t))
    (hBTop : ∀ s, B (s,1) = sourceBoundaryLoop s)
    (h₀ : ∀ s, (TopPair.Hom.fst d) (A (s,0)) ∈ L a) (h₁ : ∀ s, (TopPair.Hom.fst d) (A (s,1)) ∈ L a) :
    signedSquareClass L a a ((TopPair.Hom.fst d).hom.comp A) h₀ h₁ =
      PolygonClass.disc (X := TopCat.of Y) L a (TopPair.singularHomologyMap (P := diskBoundaryPair.{0} 2)
        (P' := TopPair.ofSubset (X := TopCat.of Y) (L a)) d Zₘ 2 complexOrientedDiskClass) := by
  let P := TopPair.ofSubset (X := TopCat.of Y) (L a)
  let src : D₂ ⟶ TopCat.of Y := TopPair.Hom.fst d
  let F : C(SQ,Y) := src.hom.comp A
  let π := (DP).singularChainComplexπ Zₘ
  let π' := P.singularChainComplexπ Zₘ
  let f := TopPair.singularChainComplexMap d Zₘ
  let c := rectChain (X := TopCat.of Y) F
  let l : (Cₛ (TopCat.of (L a))).X 1 :=
    squareSimplexChain (X := TopCat.of (L a)) (n := 1) ((signedSquareSide L a F 0 h₀).comp orientedEdge) -
      squareSimplexChain (X := TopCat.of (L a)) (n := 1) ((signedSquareSide L a F 1 h₁).comp orientedEdge)
  have hinc (t : CI) (h : ∀ s, F (s,t) ∈ L a) :
      (P.singularChainComplexShortComplex Zₘ).f.f 1
        (squareSimplexChain (X := TopCat.of (L a)) (n := 1) ((signedSquareSide L a F t h).comp orientedEdge)) =
          squareSimplexChain (X := TopCat.of Y) (n := 1) (rectEdge (X := TopCat.of Y) F t) :=
    chainComplexMap_squareSimplexChain _ _
  have hc : (Cₛ (TopCat.of Y)).d 2 1 c =
      (P.singularChainComplexShortComplex Zₘ).f.f 1 l := by
    change (Cₛ (TopCat.of Y)).d 2 1 (rectChain (X := TopCat.of Y) F) = _
    rw [d_rectChain (X := TopCat.of Y) F (fun t ↦ congrArg (fun x : D₂ ↦ src x) (hAEnds t))]
    unfold l
    rw [map_sub, hinc 0 h₀, hinc 1 h₁]
  obtain ⟨z, hz, hzClass⟩ := PolygonClass.disc_ofChains (X := TopCat.of Y) L a c l hc
  have hRead : signedSquareClass L a a F h₀ h₁ =
      PolygonClass.disc (X := TopCat.of Y) L a ((P.singularChainComplex Zₘ).homologyπ 2 z) := by
    refine (show signedSquareClass L a a F h₀ h₁ =
        PolygonClass.ofChains (X := TopCat.of Y) L c
          (PolygonClass.side (X := TopCat.of Y) L a 1 l) by
      rw [signedSquareClass]
      unfold l
      rw [map_sub]
      rfl).trans hzClass.symm
  obtain ⟨y, hy, hyClass⟩ := rectangle_source_represents A B p hBot hTop hAEnds hBEnds hBTop
  have hπ (x : (Cₛ D₂).X 2) : f.f 2 (π.f 2 x) = π'.f 2 ((𝔐 src).f 2 x) := by
    exact (ConcreteCategory.congr_hom (congrArg (fun g ↦ g.f 2)
      (TopPair.singularChainComplexπ_pair_naturality d Zₘ)) x).symm
  have hfcyc : (P.singularChainComplex Zₘ).iCycles 2 (cyclesMap f 2 y) = π'.f 2 c := by
    rw [moduleCat_iCycles_cyclesMap_apply, hy]
    exact (hπ (rectChain A)).trans (congrArg (π'.f 2) (map_rectChain src A))
  have hzEq : z = cyclesMap f 2 y := by
    exact (ModuleCat.mono_iff_injective ((P.singularChainComplex Zₘ).iCycles 2)).1
      inferInstance (hz.trans hfcyc.symm)
  have hfClass : (P.singularChainComplex Zₘ).homologyπ 2 (cyclesMap f 2 y) =
      TopPair.singularHomologyMap d Zₘ 2 complexOrientedDiskClass := by
    rw [← moduleCat_homologyMap_homologyπ, hyClass]
  exact hRead.trans (congrArg (PolygonClass.disc (X := TopCat.of Y) L a)
    ((congrArg ((P.singularChainComplex Zₘ).homologyπ 2) hzEq).trans hfClass))

end JainFirst.Floer
