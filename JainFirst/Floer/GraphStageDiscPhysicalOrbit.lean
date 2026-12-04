module

public import JainFirst.Floer.GraphActiveDiscPhysicalOrbit
public import JainFirst.Floer.GraphStageDiscRegularity
public import JainFirst.Floer.GraphDiscRightSliceNormalization
public import JainFirst.Floer.GraphConstantRoundRegularity
public import JainFirst.Floer.GraphDiscPhysicalOrbitProductSection
public import JainFirst.Floer.GraphDiscPhysicalOrbitRegroupSection
public import JainFirst.Floer.GraphDiscRegroupSectionGeometry
public import JainFirst.Floer.GraphDiscPhysicalOrbitActiveFactor
import all JainFirst.Floer.GraphActiveDiscRegularity
import all JainFirst.Floer.GraphActiveDiscSlicedSection
import all JainFirst.Floer.GraphActiveDiscSliceNormalization
import all JainFirst.Floer.GraphDiscRightSliceNormalization
import all JainFirst.Floer.GraphDiscProductSlicedSection
import all JainFirst.Floer.GraphDiscRegroupSlicedSection
import all JainFirst.Floer.GraphDiscActiveFactor
import all JainFirst.Floer.GraphCliffordDiscSection
import all JainFirst.Floer.GraphCliffordDiscTube
import all JainFirst.Floer.GraphConstantRoundRegularity
import all JainFirst.Floer.GraphDiscProductRegularity
import all JainFirst.Floer.GraphDiscRegroupSectionGeometry
import all JainFirst.Floer.GraphDiscSectionRegularity
import all JainFirst.Floer.GraphDiscPiRegularSection
import all JainFirst.Floer.GraphDiscRegroupRegularity
import all JainFirst.Floer.GraphStageDiscTube
import all JainFirst.Floer.GraphStageDiscRegroup
import all JainFirst.Pairwise.GraphStageNativeFibre

/-!
# Physical source-orbit jets for every original graph-stage branch

The actual nonlinear section is constructed together with its true full
Fréchet derivative. Every replaced edge contributes the original
constant antidiagonal operator of index two. Every unreplaced edge has
two scalar equator operators, except for the unique moving hemisphere.
Finite products and the literal dart regrouping give an onto Fredholm
derivative of index twice the edge count plus two. The last theorem
retains each original full class, quotient point, mark and evaluation.
The active hemisphere also supplies both original conformal source
directions on that same selected whole-product section.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type} [Fintype E] [DecidableEq E]
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => ModelWithCorners.prod (𝓡 2) (𝓡 2)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "J₂" => discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure

/-- The selected edge carries the actual two source directions of its
unique moving hemisphere, with the original other dart unchanged. -/
theorem exists_graphStageActivePairPhysicalSection (hq : 2 < q) (s : Finset E)
    (e : E) (he : e ∉ s) (b k : Bool) (p : edgeStage s) :
    Nonempty (GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞)) (graphStageEquatorPairPlanes e b e) J₂
      (fun z ↦ ((graphStageRoundStandardDisc s e he b k p).val z (e, false),
        (graphStageRoundStandardDisc s e he b k p).val z (e, true)))
      (roundDiscSphereEquator ×ˢ roundDiscSphereEquator) 4) := by
  let a (d : Bool) := graphStageBoundaryPhase s e he d false p
  have hscalar (b d : Bool) (z : ℂ) :
      (if d = b then OnePoint.homeomorphSphere
          (EquatorDisc.standard k (graphCliffordHemispherePhase k (a d)) z)
        else (roundDiscSphereEquatorPoint (a d)).val) =
        (graphStageRoundStandardDisc s e he b k p).val z (e, d) := by
    have h := graphStageTube_scalar_zero hq s e he b k p e he d z
    rw [graphCliffordFactorMap_zero] at h
    simpa only [a, Prod.mk.injEq, true_and, decide_eq_true_eq] using h
  cases b
  · let active := graphCliffordActivePhysicalSlicedSection hq k (a false)
    have hconstant : (graphCliffordFactorMap hq k (a true) false 0) =
        fun _ ↦ (roundDiscSphereEquatorPoint (a true)).val :=
      roundDiscEquatorNativeMap_zero hq (a true)
    have c := graphCliffordFactorRegularSection hq k (a true) false
    rw [hconstant] at c
    have H := graphDiscProductPhysicalSlicedSectionLeft
      (graphCliffordFactorPlanes true) (graphCliffordFactorPlanes false)
      TiltedTorus.sphereStructure TiltedTorus.sphereStructure
      (graphCliffordFactorMap hq k (a false) true 0)
      (roundDiscSphereEquatorPoint (a true)).val roundDiscSphereEquator roundDiscSphereEquator
      3 1 active c
    have hc : (fun z ↦ (graphCliffordFactorMap hq k (a false) true 0 z,
        (roundDiscSphereEquatorPoint (a true)).val)) =
        (fun z ↦ ((graphStageRoundStandardDisc s e he false k p).val z (e, false),
          (graphStageRoundStandardDisc s e he false k p).val z (e, true))) := by
      funext z
      apply Prod.ext
      · rw [graphCliffordFactorMap_zero]
        simpa only [ite_true] using hscalar false false z
      · simpa only [Bool.true_eq_false, ite_false] using hscalar false true z
    have hP : (fun z ↦ (graphCliffordFactorPlanes true z).prod
        (graphCliffordFactorPlanes false z)) = graphStageEquatorPairPlanes e false e := by
      funext z
      simp only [graphStageEquatorPairPlanes, Prod.mk.injEq, true_and,
        decide_true, Bool.true_eq_false, decide_false]
    rw [hc, hP] at H
    exact ⟨H⟩
  · let active := graphCliffordActivePhysicalSlicedSection hq k (a true)
    have hconstant : (graphCliffordFactorMap hq k (a false) false 0) =
        fun _ ↦ (roundDiscSphereEquatorPoint (a false)).val :=
      roundDiscEquatorNativeMap_zero hq (a false)
    have c := graphCliffordFactorRegularSection hq k (a false) false
    rw [hconstant] at c
    have H := graphDiscProductPhysicalSlicedSectionRight
      (graphCliffordFactorPlanes false) (graphCliffordFactorPlanes true)
      TiltedTorus.sphereStructure TiltedTorus.sphereStructure
      (roundDiscSphereEquatorPoint (a false)).val (graphCliffordFactorMap hq k (a true) true 0)
      roundDiscSphereEquator roundDiscSphereEquator 1 3 c active
    have hc : (fun z ↦ ((roundDiscSphereEquatorPoint (a false)).val,
        graphCliffordFactorMap hq k (a true) true 0 z)) =
        (fun z ↦ ((graphStageRoundStandardDisc s e he true k p).val z (e, false),
          (graphStageRoundStandardDisc s e he true k p).val z (e, true))) := by
      funext z
      apply Prod.ext
      · simpa only [Bool.false_eq_true, ite_false] using hscalar true false z
      · rw [graphCliffordFactorMap_zero]
        simpa only [ite_true] using hscalar true true z
    have hP : (fun z ↦ (graphCliffordFactorPlanes false z).prod
        (graphCliffordFactorPlanes true z)) = graphStageEquatorPairPlanes e true e := by
      funext z
      simp only [graphStageEquatorPairPlanes, Prod.mk.injEq, true_and,
        Bool.false_eq_true, decide_false, decide_true]
    rw [hc, hP] at H
    exact ⟨H⟩

/-- All antidiagonal and equator factors are genuinely constructed,
assembled and transported to the original graph completion and manifold. -/
theorem exists_graphStageDiscPhysicalSlicedSection (hq : 2 < q) (s : Finset E)
    (e : E) (he : e ∉ s) (b k : Bool) (p : edgeStage s) :
    Nonempty (GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞)) (graphStageDiscPlanes s e b p)
      (potentialProductStructure (Dart E))
      (fun z ↦ (graphStageRoundStandardDisc s e he b k p).val z) (edgeStage s)
      (2 * (Fintype.card E : ℤ) + 2)) := by
  let : Nonempty E := ⟨e⟩
  let P := graphStageDiscFactorPlanes s e b p
  let n : E → ℤ := fun j ↦ if j = e then 4 else 2
  let u := graphStageRoundStandardDisc s e he b k p
  let S (j : E) : Set (UnitSphere × UnitSphere) :=
    if j ∈ s then {y | y.2 = -y.1} else roundDiscSphereEquator ×ˢ roundDiscSphereEquator
  let c : ℂ → E → UnitSphere × UnitSphere := fun z j ↦
    (u.val z (j, false), u.val z (j, true))
  have hex (j : E) : Nonempty (GraphDiscRegularSection (p := (q : ℝ≥0∞)) (P j) J₂
      (fun z ↦ c z j) (S j) (n j)) := by
    by_cases hj : j ∈ s
    · have hje : j ≠ e := fun h ↦ he (h ▸ hj)
      have hanti : p.val (j, true) = -p.val (j, false) := by
        apply Subtype.ext
        simpa only [edgeStage, mem_ofPred_eq, ite_eq_left hj, coe_neg_sphere] using p.property j
      have hc : (fun _ : ℂ ↦ (p.val (j, false), -p.val (j, false))) = (fun z ↦ c z j) := by
        funext z
        simp only [c, u, graphStageTube_coordinate, Prod.mk.injEq, hje, false_and, ite_false, hanti]
      have hP : P j = graphConstantAntidiagonalPlanes (p.val (j, false)) := by
        dsimp only [P, graphStageDiscFactorPlanes]
        exact ite_eq_left hj
      rw [hP]
      have h := exists_graphConstantAntidiagonalDiscRegularSection hq (p.val (j, false))
      rw [hc] at h
      simpa only [S, ite_eq_left hj, n, ite_eq_right hje] using h
    · have hP : P j = graphStageEquatorPairPlanes e b j := by
        dsimp only [P, graphStageDiscFactorPlanes]
        exact ite_eq_right hj
      rw [hP]
      simpa only [S, ite_eq_right hj, n] using
        exists_graphStageEquatorPairRegularSection hq s e he b k p j hj
  have ha : Nonempty (GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞)) (P e) J₂
      (fun z ↦ c z e) (S e) (n e)) := by
    have hP : P e = graphStageEquatorPairPlanes e b e := by
      dsimp only [P, graphStageDiscFactorPlanes]
      exact ite_eq_right he
    rw [hP]
    simpa only [c, u, S, ite_eq_right he, n, ite_true] using
      exists_graphStageActivePairPhysicalSection hq s e he b k p
  have hconstant : ∀ j, j ≠ e → ∃ y : UnitSphere × UnitSphere,
      (fun z ↦ c z j) = fun _ ↦ y := by
    intro j hj
    refine ⟨(p.val (j, false), p.val (j, true)), ?_⟩
    funext z
    simp only [c, u, graphStageTube_coordinate, Prod.mk.injEq, hj, false_and, ite_false]
  obtain ⟨d₀⟩ := exists_graphDiscPiPhysicalSlicedSection_of_active P (fun _ ↦ J₂) graphStageGroupedStructure
    graphStageGroupedStructure_apply (fun j z ↦ c z j) S n e hex hconstant ha
  let R := graphStageRegroupLinear (E := E)
  let Ψ := graphStageRegroupDiffeomorph (E := E)
  have h := graphDiscRegroupPhysicalSlicedSection R Ψ (graphDiscPiPlanes P)
    (potentialProductStructure (Dart E)) graphStageGroupedStructure
    (fun y w ↦ SmoothAlmostComplexStructure.mfderiv_pullback_apply Ψ.symm
      (potentialProductStructure (Dart E)) y w) c (Set.pi Set.univ S) (∑ j, n j) d₀
  have hc : Ψ.symm ∘ c = (fun z ↦ u.val z) := by
    funext z d
    rcases d with ⟨j, a⟩
    cases a <;> rfl
  have hs : Ψ ⁻¹' Set.pi Set.univ S = edgeStage s := by
    ext x
    constructor
    · intro hx j
      have hp := hx j (Set.mem_univ j)
      change (x (j, false), x (j, true)) ∈ S j at hp
      by_cases hj : j ∈ s
      · rw [ite_eq_left hj]
        have ha : x (j, true) = -x (j, false) := by
          simpa only [S, ite_eq_left hj, mem_ofPred_eq] using hp
        simpa only [coe_neg_sphere] using congrArg Subtype.val ha
      · rw [ite_eq_right hj]
        have ha : x (j, false) ∈ roundDiscSphereEquator ∧ x (j, true) ∈ roundDiscSphereEquator := by
          simpa only [S, ite_eq_right hj, mem_prod] using hp
        intro a
        cases a
        · exact ha.1
        · exact ha.2
    · intro hx j hj₀
      change (x (j, false), x (j, true)) ∈ S j
      by_cases hj : j ∈ s
      · change (x (j, false), x (j, true)) ∈
          (if j ∈ s then {y : UnitSphere × UnitSphere | y.2 = -y.1}
            else roundDiscSphereEquator ×ˢ roundDiscSphereEquator)
        rw [ite_eq_left hj]
        apply Subtype.ext
        simpa only [edgeStage, mem_ofPred_eq, ite_eq_left hj, coe_neg_sphere] using hx j
      · change (x (j, false), x (j, true)) ∈
          (if j ∈ s then {y : UnitSphere × UnitSphere | y.2 = -y.1}
            else roundDiscSphereEquator ×ˢ roundDiscSphereEquator)
        rw [ite_eq_right hj]
        have ha : ∀ a : Bool, (x (j, a) : Vec3) 2 = 0 := by
          simpa only [edgeStage, mem_ofPred_eq, ite_eq_right hj] using hx j
        exact ⟨ha false, ha true⟩
  have hn : (∑ j, n j) = 2 * (Fintype.card E : ℤ) + 2 := by
    calc
      (∑ j, n j) = ∑ j : E, ((2 : ℤ) + if j = e then 2 else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j = e <;> simp [n, hj]
      _ = _ := by simp [Finset.sum_add_distrib, mul_comm]
  rw [hc, hs, hn] at h
  exact ⟨h⟩

/-- The nonlinear residuals are attached to every original native
Maslov-two evaluation fibre, with its exact full class, original quotient
point and source mark normalized to one. -/
theorem exists_graphStageNativeFibrePhysicalSlicedSection {V : Type} [Fintype V]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (hq : 2 < q)
    (s : Finset E) (p : edgeStage s)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ (some s)) p) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → F),
        Nonempty (GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞)) planes (potentialProductStructure (Dart E))
          u.map.val.toFun (edgeStage s) (2 * (Fintype.card E : ℤ) + 2)) := by
  rcases a with ⟨⟨B, hμ⟩, ⟨a, ha⟩⟩
  obtain ⟨e, he, b, k, rfl⟩ :=
    (NativeGraphStage.maslovTwoClass_has_disc_iff G φ s B hμ p).1 ⟨a⟩
  let u := graphStageClassMarkedSection s e he b k p p
  have hquot : (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1
      (graphStageDiscClass s e he b k p)) = a := by
    apply (graphStageClassEvaluationHomeomorph s e he b k p).injective
    rw [graphStageClassEvaluationHomeomorph_apply, graphStageClassEvaluationHomeomorph_apply]
    change u.map.val.eval (u.mark 0) = DiscModuli.eval 0 a
    exact (graphStageClassMarkedSection_eval s e he b k p p).trans ha.symm
  exact ⟨u, hquot, Subtype.ext (graphStageClassMarkedSection_mark s e he b k p p),
    graphStageDiscPlanes s e b p, exists_graphStageDiscPhysicalSlicedSection hq s e he b k p⟩

end JainFirst.NativeInterface.V2
