module

public import JainFirst.Floer.GraphActiveDiscRegularity
public import JainFirst.Floer.GraphConstantRoundRegularity
public import JainFirst.Floer.GraphDiscProductRegularity
public import JainFirst.Floer.GraphDiscRegroupRegularity
public import JainFirst.Floer.GraphDiscRegroupSectionGeometry
public import JainFirst.Floer.GraphDiscPiRegularSection
import all JainFirst.Floer.GraphActiveDiscRegularity
import all JainFirst.Floer.GraphCliffordDiscSection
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
# Full regularity of every original graph-stage disc branch

The actual nonlinear section is constructed together with its true full
Fréchet derivative. Every replaced edge contributes the original
constant antidiagonal operator of index two. Every unreplaced edge has
two scalar equator operators, except for the unique moving hemisphere.
Finite products and the literal dart regrouping give an onto Fredholm
derivative of index twice the edge count plus two. The last theorem
retains each original full class, quotient point, mark and evaluation.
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

/-- Each original unreplaced edge receives the two-factor nonlinear
section with its exact original standard-disc centre. -/
theorem exists_graphStageEquatorPairRegularSection (hq : 2 < q) (s : Finset E)
    (e : E) (he : e ∉ s) (b k : Bool) (p : edgeStage s) (j : E) (hj : j ∉ s) :
    Nonempty (GraphDiscRegularSection (p := (q : ℝ≥0∞)) (graphStageEquatorPairPlanes e b j) J₂
      (fun z ↦ ((graphStageRoundStandardDisc s e he b k p).val z (j, false),
        (graphStageRoundStandardDisc s e he b k p).val z (j, true)))
      (roundDiscSphereEquator ×ˢ roundDiscSphereEquator) (if j = e then 4 else 2)) := by
  let a (d : Bool) := graphStageBoundaryPhase s j hj d false p
  let moving (d : Bool) := decide ((j, d) = (e, b))
  let P (d : Bool) := graphCliffordFactorPlanes (moving d)
  let m (d : Bool) := graphCliffordFactorMap hq k (a d) (moving d)
  have h := exists_graphDiscProductRegularSection (P false) (P true)
    TiltedTorus.sphereStructure TiltedTorus.sphereStructure (m false 0) (m true 0)
    roundDiscSphereEquator roundDiscSphereEquator
    (if moving false then 3 else 1) (if moving true then 3 else 1)
    (graphCliffordFactorRegularSection hq k (a false) (moving false))
    (graphCliffordFactorRegularSection hq k (a true) (moving true))
  have hc : (fun z ↦ (m false 0 z, m true 0 z)) =
      (fun z ↦ ((graphStageRoundStandardDisc s e he b k p).val z (j, false),
        (graphStageRoundStandardDisc s e he b k p).val z (j, true))) := by
    funext z
    exact Prod.ext (graphStageTube_scalar_zero hq s e he b k p j hj false z)
      (graphStageTube_scalar_zero hq s e he b k p j hj true z)
  have hn : (if moving false then (3 : ℤ) else 1) +
      (if moving true then 3 else 1) = (if j = e then 4 else 2) := by
    by_cases hje : j = e
    · subst j
      cases b <;> simp [moving]
    · simp [moving, hje]
  rw [hc, hn] at h
  exact h

/-- All antidiagonal and equator factors are genuinely constructed,
assembled and transported to the original graph completion and manifold. -/
theorem exists_graphStageDiscRegularSection (hq : 2 < q) (s : Finset E)
    (e : E) (he : e ∉ s) (b k : Bool) (p : edgeStage s) :
    Nonempty (GraphDiscRegularSection (p := (q : ℝ≥0∞)) (graphStageDiscPlanes s e b p)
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
  let d := fun j ↦ Classical.choice (hex j)
  obtain ⟨d₀⟩ := exists_graphDiscPiRegularSection P (fun _ ↦ J₂) graphStageGroupedStructure
    graphStageGroupedStructure_apply (fun j z ↦ c z j) S n d
  let R := graphStageRegroupLinear (E := E)
  let Ψ := graphStageRegroupDiffeomorph (E := E)
  have h := exists_graphDiscRegroupRegularSection R Ψ (graphDiscPiPlanes P)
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
  exact h

/-- The nonlinear residuals are attached to every original native
Maslov-two evaluation fibre, with its exact full class, original quotient
point and source mark normalized to one. -/
theorem exists_graphStageNativeFibreRegularSection {V : Type} [Fintype V]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (hq : 2 < q)
    (s : Finset E) (p : edgeStage s)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ (some s)) p) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → F),
        Nonempty (GraphDiscRegularSection (p := (q : ℝ≥0∞)) planes (potentialProductStructure (Dart E))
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
    graphStageDiscPlanes s e b p, exists_graphStageDiscRegularSection hq s e he b k p⟩

end JainFirst.NativeInterface.V2
