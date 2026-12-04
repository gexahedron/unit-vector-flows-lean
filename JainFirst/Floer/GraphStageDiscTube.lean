module

public import JainFirst.Floer.GraphCliffordDiscTube
public import JainFirst.Floer.GraphConstantRoundFactors
public import JainFirst.Floer.GraphStageDiscRegroup
public import JainFirst.Floer.RoundDiscProductTube
public import JainFirst.Floer.RoundDiscProductEquatorPhysical
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameRead
public import JainFirst.Pairwise.GraphStageNativeFibre
import all JainFirst.Floer.GraphDiscPiTube
import all JainFirst.Floer.GraphDiscRegroupTube
import all JainFirst.Floer.GraphCliffordDiscTube
import all JainFirst.Floer.GraphConstantRoundFactors
import all JainFirst.Floer.GraphStageDiscRegroup
import all JainFirst.Pairwise.GraphStageNativeFibre
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.GraphStageDiscClass
import all JainFirst.Floer.RoundDiscProductConstantEquator

/-!
# Whole original mixed-stage graph-disc tubes

The inactive edges already replaced by antidiagonals receive their
genuine coupled constant tubes.  Every unreplaced edge receives the
product of its actual equator tubes, with one active hemisphere at the
specified dart.  Finite products and the literal dart pairing then give
the original completed graph source and original marked-disc centre.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [Fintype E] [DecidableEq E]
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => ModelWithCorners.prod (𝓡 2) (𝓡 2)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "S" => OnePoint.homeomorphSphere
local notation:max "W(" P ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) P

omit [Fintype E] [DecidableEq E] in
private theorem graphStageTube_phasePoint (s : Finset E) (j : E) (hj : j ∉ s)
    (d : Bool) (p : edgeStage s) :
    (roundDiscSphereEquatorPoint (graphStageBoundaryPhase s j hj d false p)).val = p.val (j, d) := by
  have h := graphStageBoundaryPhase_eval s j hj d false p
  have he : (roundDiscSphereEquatorPoint (graphStageBoundaryPhase s j hj d false p)).val =
      S ((graphStageBoundaryPhase s j hj d false p : ℂ) : OnePoint ℂ) :=
    roundRiemannSphere_apply _
  rw [he]
  simpa only [EquatorDisc.standard_apply, mul_one, hemisphereChart,
    OnePoint.affineChart_symm_apply] using h

omit [Fintype E] [DecidableEq E] in
private theorem graphStageTube_phase (s : Finset E) (j : E) (hj : j ∉ s)
    (d k : Bool) (p : edgeStage s) :
    graphStageBoundaryPhase s j hj d k p =
      graphCliffordHemispherePhase k (graphStageBoundaryPhase s j hj d false p) := by
  apply Subtype.ext
  change hemisphereChart k (OnePoint.homeomorphSphere.symm (p.val (j, d))) = _
  rw [← graphStageTube_phasePoint s j hj d p]
  have he : (roundDiscSphereEquatorPoint (graphStageBoundaryPhase s j hj d false p)).val =
      S ((graphStageBoundaryPhase s j hj d false p : ℂ) : OnePoint ℂ) := roundRiemannSphere_apply _
  rw [he, OnePoint.homeomorphSphere.symm_apply_apply]
  cases k <;> simp [hemisphereChart, graphCliffordHemispherePhase]

private theorem graphStageTube_coordinate (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p : edgeStage s) (z : ℂ) (d : Dart E) :
    (graphStageRoundStandardDisc s e he b k p).val z d =
      if d = (e, b) then S (EquatorDisc.standard k (graphStageBoundaryPhase s e he b k p) z)
        else p.val d := by
  rw [graphStageRoundStandardDisc_map, graphStageEquatorFactor_apply]
  by_cases hd : d = (e, b)
  · subst d
    simp only [Function.update_self, ite_true]
  · simp only [Function.update_of_ne hd, ite_eq_right hd]

/-- The two original scalar plane families on an unreplaced graph edge. -/
def graphStageEquatorPairPlanes (e : E) (b : Bool) (j : E) (z : ℂ) :
    Submodule ℝ (F × F) :=
  (graphCliffordFactorPlanes (decide ((j, false) = (e, b))) z).prod
    (graphCliffordFactorPlanes (decide ((j, true) = (e, b))) z)

private theorem graphStageTube_scalar_zero (hq : 2 < q) (s : Finset E)
    (e : E) (he : e ∉ s) (b k : Bool) (p : edgeStage s)
    (j : E) (hj : j ∉ s) (d : Bool) (z : ℂ) :
    graphCliffordFactorMap hq k (graphStageBoundaryPhase s j hj d false p)
      (decide ((j, d) = (e, b))) 0 z =
        (graphStageRoundStandardDisc s e he b k p).val z (j, d) := by
  rw [graphCliffordFactorMap_zero, graphStageTube_coordinate]
  by_cases hd : (j, d) = (e, b)
  · obtain ⟨hje, hdb⟩ := Prod.mk.inj hd
    subst j
    subst d
    simp only [decide_eq_true_eq, ite_true]
    rw [← graphStageTube_phase s e he b k p]
  · simp only [hd, decide_false, Bool.false_eq_true, ite_false]
    exact graphStageTube_phasePoint s j hj d p

private theorem graphStageTube_scalar_boundary (hq : 2 < q) (k : Bool) (a : Circle)
    (moving : Bool) (x : W(graphCliffordFactorPlanes moving)) (w : Circle) :
    graphCliffordFactorMap hq k a moving x w ∈ roundDiscSphereEquator := by
  cases moving
  · change roundDiscEquatorNativeMap hq a x w ∈ roundDiscSphereEquator
    rw [roundDiscEquatorNativeMap_real_boundary]
    exact (roundDiscEquatorRealPoint a _).property
  · cases k
    · change roundTorusMovingHemisphereDiscNativeMap hq a x w ∈ roundDiscSphereEquator
      obtain ⟨r, _, hm⟩ := roundTorusMovingHemisphereDiscNativeMap_real_boundary hq a x w
      rw [hm]
      exact (roundDiscEquatorRealPoint (a * w) (r / 2)).property
    · change TiltedTorus.sphereRotation roundTorusMovingHemisphereDiscReciprocalRotation
        (roundTorusMovingHemisphereDiscNativeMap hq a⁻¹ x w) ∈ roundDiscSphereEquator
      obtain ⟨r, _, hm⟩ := roundTorusMovingHemisphereDiscNativeMap_real_boundary hq a⁻¹ x w
      rw [hm]
      obtain ⟨c, hc⟩ := surjective_roundDiscSphereEquatorPoint
        (roundDiscEquatorRealPoint (a⁻¹ * w) (r / 2))
      rw [← congrArg Subtype.val hc, roundTorusMovingHemisphereDiscReciprocal_circle]
      exact (roundDiscSphereEquatorPoint c⁻¹).property

/-- Construct the true native pair tube on every unreplaced edge,
retaining its actual two coordinates of the original standard disc. -/
theorem exists_graphStageEquatorPairTube (hq : 2 < q) (s : Finset E)
    (e : E) (he : e ∉ s) (b k : Bool) (p : edgeStage s) (j : E) (hj : j ∉ s) :
    ∃ (U core : Set W(graphStageEquatorPairPlanes e b j))
      (m : W(graphStageEquatorPairPlanes e b j) → ℂ → UnitSphere × UnitSphere),
      IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
      m 0 = (fun z ↦ ((graphStageRoundStandardDisc s e he b k p).val z (j, false),
        (graphStageRoundStandardDisc s e he b k p).val z (j, true))) ∧
      TubularChartRealization (I := I₂) closedDisc μ (q : ℝ≥0∞) jet
        (ContinuousLinearMap.id ℝ _) W(graphStageEquatorPairPlanes e b j).subtypeL
        (fun _ ↦ (0 : Fin 0 → ℝ)) U core m ∧
      ∀ x ∈ U, ∀ w : Circle,
        (m x w).1 ∈ roundDiscSphereEquator ∧ (m x w).2 ∈ roundDiscSphereEquator := by
  let a (d : Bool) := graphStageBoundaryPhase s j hj d false p
  let moving (d : Bool) := decide ((j, d) = (e, b))
  let P (d : Bool) := graphCliffordFactorPlanes (moving d)
  let m (d : Bool) := graphCliffordFactorMap hq k (a d) (moving d)
  obtain ⟨hU₀, h0₀, hc₀, hd₀, ht₀⟩ := graphCliffordFactor_tubularRealization hq k (a false) (moving false)
  obtain ⟨hU₁, h0₁, hc₁, hd₁, ht₁⟩ := graphCliffordFactor_tubularRealization hq k (a true) (moving true)
  obtain ⟨U, core, hU, h0, hc, hd, _, _, ht⟩ :=
    exists_roundDiscProduct_tubularRealization hU₀ hU₁ h0₀ h0₁ hc₀ hc₁ hd₀ hd₁ ht₀ ht₁
  refine ⟨U, core, roundDiscProductMap (m false) (m true), hU, h0, hc, hd, ?_, ht, ?_⟩
  · funext z
    change (m false (roundDiscProductDomainEquiv (P false) (P true) 0).1 z,
      m true (roundDiscProductDomainEquiv (P false) (P true) 0).2 z) = _
    rw [(roundDiscProductDomainEquiv (P false) (P true)).map_zero]
    exact Prod.ext (graphStageTube_scalar_zero hq s e he b k p j hj false z)
      (graphStageTube_scalar_zero hq s e he b k p j hj true z)
  · intro x hx w
    exact ⟨graphStageTube_scalar_boundary hq k (a false) (moving false) _ w,
      graphStageTube_scalar_boundary hq k (a true) (moving true) _ w⟩

/-- Each original stage edge carries either its coupled antidiagonal
tangent condition or the exact two equator/hemisphere conditions. -/
def graphStageDiscFactorPlanes (s : Finset E) (e : E) (b : Bool) (p : edgeStage s)
    (j : E) : ℂ → Submodule ℝ (F × F) :=
  if j ∈ s then graphConstantAntidiagonalPlanes (p.val (j, false))
    else graphStageEquatorPairPlanes e b j

/-- The native boundary family on the original complete dart model. -/
def graphStageDiscPlanes (s : Finset E) (e : E) (b : Bool) (p : edgeStage s) :
    ℂ → Submodule ℝ (Dart E → F) :=
  graphDiscRegroupPlanes graphStageRegroupLinear
    (graphDiscPiPlanes (graphStageDiscFactorPlanes s e b p))

/-- Every normalized hemisphere branch on every mixed stage has a whole
finite-radius native tube on the original graph completion. Its centre
is exactly the existing original marked hemisphere insertion. -/
theorem exists_graphStageDiscTube (hq : 2 < q) (s : Finset E)
    (e : E) (he : e ∉ s) (b k : Bool) (p : edgeStage s) :
    ∃ (U core : Set W(graphStageDiscPlanes s e b p))
      (m : W(graphStageDiscPlanes s e b p) → ℂ → Dart E → UnitSphere),
      IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
      m 0 = (fun z ↦ (graphStageRoundStandardDisc s e he b k p).val z) ∧
      TubularChartRealization (I := Iₛ) closedDisc μ (q : ℝ≥0∞) jet
        (ContinuousLinearMap.id ℝ _) W(graphStageDiscPlanes s e b p).subtypeL
        (fun _ ↦ (0 : Fin 0 → ℝ)) U core m ∧
      (∀ x ∈ U, ∀ w : Circle, m x w ∈ edgeStage s) ∧
      ∀ x ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ (m x) closedDisc := by
  let : Nonempty E := ⟨e⟩
  let P := graphStageDiscFactorPlanes s e b p
  let u := graphStageRoundStandardDisc s e he b k p
  let Support (j : E) : Set (UnitSphere × UnitSphere) :=
    {y | if j ∈ s then y.2 = -y.1
      else y.1 ∈ roundDiscSphereEquator ∧ y.2 ∈ roundDiscSphereEquator}
  have hex (j : E) : ∃ (U core : Set W(P j)) (m : W(P j) → ℂ → UnitSphere × UnitSphere),
      IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
      m 0 = (fun z ↦ (u.val z (j, false), u.val z (j, true))) ∧
      TubularChartRealization (I := I₂) closedDisc μ (q : ℝ≥0∞) jet
        (ContinuousLinearMap.id ℝ _) W(P j).subtypeL
        (fun _ ↦ (0 : Fin 0 → ℝ)) U core m ∧
      ∀ x ∈ U, ∀ w : Circle, m x w ∈ Support j := by
    by_cases hj : j ∈ s
    · have hje : j ≠ e := fun h ↦ he (h ▸ hj)
      have hanti : p.val (j, true) = -p.val (j, false) := by
        apply Subtype.ext
        simpa only [edgeStage, mem_ofPred_eq, ite_eq_left hj, coe_neg_sphere] using p.property j
      obtain ⟨U, core, m, hU, h0, hc, hd, hm0, ht, hB, _⟩ :=
        exists_graphConstantAntidiagonalDiscTube hq (p.val (j, false))
      have hm0' : m 0 = (fun z ↦ (u.val z (j, false), u.val z (j, true))) := by
        rw [hm0]
        funext z
        simp only [u, graphStageTube_coordinate, Prod.mk.injEq, hje, false_and, ite_false, hanti]
      have hP : P j = graphConstantAntidiagonalPlanes (p.val (j, false)) := by
        dsimp only [P, graphStageDiscFactorPlanes]
        exact ite_eq_left hj
      rw [hP]
      refine ⟨U, core, m, hU, h0, hc, hd, hm0', ht, ?_⟩
      intro x hx w
      simpa only [Support, mem_ofPred_eq, ite_eq_left hj] using hB x hx w
    · have hP : P j = graphStageEquatorPairPlanes e b j := by
        dsimp only [P, graphStageDiscFactorPlanes]
        exact ite_eq_right hj
      rw [hP]
      obtain ⟨U, core, m, hU, h0, hc, hd, hm0, ht, hB⟩ :=
        exists_graphStageEquatorPairTube hq s e he b k p j hj
      refine ⟨U, core, m, hU, h0, hc, hd, hm0, ht, ?_⟩
      intro x hx w
      simpa only [Support, mem_ofPred_eq, ite_eq_right hj] using hB x hx w
  choose U C m hU h0 hc hd hm0 ht hB using hex
  obtain ⟨U₀, core, hU₀, hc₀, hcoreU, hdense, hfactorU, _, htube⟩ :=
    exists_graphDiscPi_tubularRealization hU h0 hc hd ht
  let R := graphStageRegroupLinear (E := E)
  let Ψ := graphStageRegroupDiffeomorph (E := E)
  let A := graphDiscRegroupDomain (p := (q : ℝ≥0∞)) R (graphDiscPiPlanes P)
  let m₀ : W(graphStageDiscPlanes s e b p) → ℂ → Dart E → UnitSphere :=
    fun x z ↦ Ψ.symm (graphDiscPiMap m (A x) z)
  obtain ⟨hopen, hzero, hsub, hdense'⟩ := graphDiscRegroup_neighbourhood R
    (graphDiscPiPlanes P) hU₀ hc₀ hcoreU hdense
  have hT := graphDiscRegroup_tube R Ψ (graphDiscPiPlanes P) htube
  refine ⟨A ⁻¹' U₀, A ⁻¹' core, m₀, hopen, hzero, hsub, hdense', ?_, hT, ?_,
    graphDiscTube_core_smooth _ hsub hT⟩
  · funext z
    apply Ψ.injective
    change Ψ (m₀ 0 z) = Ψ (u.val z)
    rw [show Ψ (m₀ 0 z) = graphDiscPiMap m (A 0) z from Ψ.apply_symm_apply _, A.map_zero]
    funext j
    change m j (graphDiscPiDomainEquiv P 0 j) z = (u.val z (j, false), u.val z (j, true))
    rw [(graphDiscPiDomainEquiv P).map_zero]
    exact congrFun (hm0 j) z
  · intro x hx w j
    have hb : Ψ (m₀ x w) j ∈ Support j := by
      rw [show Ψ (m₀ x w) = graphDiscPiMap m (A x) w from Ψ.apply_symm_apply _]
      exact hB j _ (hfactorU (A x) hx j) w
    change (m₀ x w (j, false), m₀ x w (j, true)) ∈ Support j at hb
    by_cases hj : j ∈ s
    · rw [ite_eq_left hj]
      have h : (m₀ x w (j, true)) = -(m₀ x w (j, false)) := by
        simpa only [Support, mem_ofPred_eq, ite_eq_left hj] using hb
      simpa only [coe_neg_sphere] using congrArg Subtype.val h
    · rw [ite_eq_right hj]
      have h : m₀ x w (j, false) ∈ roundDiscSphereEquator ∧
          m₀ x w (j, true) ∈ roundDiscSphereEquator := by
        simpa only [Support, mem_ofPred_eq, ite_eq_right hj] using hb
      intro d
      cases d
      · exact h.1
      · exact h.2

/-- The complete original native Maslov-two fibre receives the same
constructed tubes. Classification supplies the exact full class and
evaluation homeomorphism identifies the same original quotient point. -/
theorem exists_graphStageNativeFibreTube {V : Type} [Fintype V]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (hq : 2 < q)
    (s : Finset E) (p : edgeStage s)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ (some s)) p) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → F),
        ∃ (U core : Set W(planes)) (m : W(planes) → ℂ → Dart E → UnitSphere),
          IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
          m 0 = u.map.val.toFun ∧
          TubularChartRealization (I := Iₛ) closedDisc μ (q : ℝ≥0∞) jet
            (ContinuousLinearMap.id ℝ _) W(planes).subtypeL
            (fun _ ↦ (0 : Fin 0 → ℝ)) U core m ∧
          (∀ x ∈ U, ∀ w : Circle, m x w ∈ edgeStage s) ∧
          ∀ x ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ (m x) closedDisc := by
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
  obtain ⟨U, core, m, hU, h0, hc, hd, hm0, ht, hB, hs⟩ :=
    exists_graphStageDiscTube hq s e he b k p
  exact ⟨u, hquot, Subtype.ext (graphStageClassMarkedSection_mark s e he b k p p),
    graphStageDiscPlanes s e b p, U, core, m, hU, h0, hc, hd, hm0, ht, hB, hs⟩

end JainFirst.NativeInterface.V2
