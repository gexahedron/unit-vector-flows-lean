module

public import JainFirst.Floer.GraphDiscPiTube
public import JainFirst.Floer.GraphVertexDiscRegroup
public import JainFirst.Floer.GraphConstantRoundFactors
public import JainFirst.Floer.RoundTrineDiscNativeTube
public import JainFirst.Pairwise.GraphVertexNativeEnergy
import all JainFirst.Floer.GraphDiscPiTube
import all JainFirst.Floer.GraphDiscRegroupTube
import all JainFirst.Native.TrineDiscEvaluationHomeomorph
import all JainFirst.PaperFaithful.Pearl2.RegularityRepresentative

/-!
# Whole original graph-vertex disc tubes

One actual moving trine factor and all the actual inactive constant trines
are assembled in the finite native completion.  The incidence regrouping
then gives the original dart manifold and original raw tangent model.
The zero map is the existing marked section, with its original full class
and prescribed boundary evaluation.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) P
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ triangleModel)
local notation "Iₛ" => sphereProductModel (Dart E)

/-- Exactly one moving round trine plane family; every other factor is
the literal embedded tangent image at the original graph point. -/
def graphVertexDiscFactorPlanes (v : V) (i : Fin 3) (p : G.vertexConstraint) (w : V) :
    ℂ → Submodule ℝ RoundTrineAmbientModel :=
  if w = v then roundTrineAmbientPlanes i
    else graphConstantTrinePlanes (vertexEvaluationPoint G φ p w)

/-- Boundary planes on the original dart tangent model, with the same
incidence regrouping that acts on the physical manifold. -/
def graphVertexDiscPlanes (v : V) (i : Fin 3) (p : G.vertexConstraint) :
    ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) :=
  graphDiscRegroupPlanes (graphVertexRegroupLinear G φ)
    (graphDiscPiPlanes (graphVertexDiscFactorPlanes G φ v i p))

/-- Every normalized branch at every original graph-vertex point has a
whole native finite-radius tube, centred on the existing full marked disc.
There are no assumed inactive-factor tubes or product source equivalences. -/
theorem exists_graphVertexDiscTube (hq : 2 < q) (v : V) (i : Fin 3)
    (p : G.vertexConstraint) :
    ∃ (U core : Set W(graphVertexDiscPlanes G φ v i p))
      (m : W(graphVertexDiscPlanes G φ v i p) → ℂ → Dart E → UnitSphere),
      IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
      m 0 = (fun z ↦ (graphVertexClassMarkedSection G φ v i p p).map.val z) ∧
      TubularChartRealization (I := Iₛ) closedDisc μ (q : ℝ≥0∞) jet
        (ContinuousLinearMap.id ℝ _) W(graphVertexDiscPlanes G φ v i p).subtypeL
        (fun _ ↦ (0 : Fin 0 → ℝ)) U core m ∧
      (∀ x ∈ U, ∀ w : Circle, m x w ∈ G.vertexConstraint) ∧
      ∀ x ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ (m x) closedDisc := by
  let : Nonempty V := ⟨v⟩
  let a := vertexEvaluationPoint G φ p v
  let g := trineEvaluationRotation i a
  let b : ℂ → TrineProduct := fun z ↦
    (triangleClassMarkedSection i a).map.val z
  have hb (z : ℂ) : b z = triangleProjectiveRotation g (riemannTrineToRound (rotatedTrineDisc i z)) :=
    triangleRotatedReference_apply i g z
  obtain ⟨ca, _, _, Ua, Ca, ma, _, _, _, _, _, _, hUa, h0a, hCa, hDa, hMa, hTa, _, hGraph, _⟩ :=
    exists_roundTrineDiscNativeTubularRealization hq i g
  have hBa (x : W(roundTrineAmbientPlanes i)) (hx : x ∈ Ua) (w : Circle) :
      ma x w ∈ triangle := by
    let z := JainFirst.DiscSobolev.circleInclusion w
    have hsrc := (hGraph x hx z).1
    have heq := (hGraph x hx z).2
    have hB := (ca (roundTrineDiscAmbientWeakEquiv hq i x)).property w
    rw [← heq] at hB
    have hmem := (trineRotatedAffineChart_symm_mem_triangle i g _).2 hB
    exact (trineRotatedAffineChart i g).left_inv hsrc ▸ hmem
  have hMa' : ma 0 = b := by
    rw [hMa]
    exact funext fun z ↦ (hb z).symm
  let P := graphVertexDiscFactorPlanes G φ v i p
  have hex (w : V) :
      ∃ (U core : Set W(P w)) (m : W(P w) → ℂ → TrineProduct),
        IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
        m 0 = (fun z ↦ if w = v then b z else (vertexEvaluationPoint G φ p w).val) ∧
        TubularChartRealization (I := triangleModel) closedDisc μ (q : ℝ≥0∞) jet
          (ContinuousLinearMap.id ℝ _) W(P w).subtypeL
          (fun _ ↦ (0 : Fin 0 → ℝ)) U core m ∧
        ∀ x ∈ U, ∀ z : Circle, m x z ∈ triangle := by
    by_cases hw : w = v
    · subst w
      simpa only [P, graphVertexDiscFactorPlanes, if_pos rfl] using
        (show ∃ (U core : Set W(roundTrineAmbientPlanes i))
          (m : W(roundTrineAmbientPlanes i) → ℂ → TrineProduct),
          IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧ m 0 = b ∧
          TubularChartRealization (I := triangleModel) closedDisc μ (q : ℝ≥0∞) jet
            (ContinuousLinearMap.id ℝ _) W(roundTrineAmbientPlanes i).subtypeL
            (fun _ ↦ (0 : Fin 0 → ℝ)) U core m ∧
          ∀ x ∈ U, ∀ z : Circle, m x z ∈ triangle from
          ⟨Ua, Ca, ma, hUa, h0a, hCa, hDa, hMa', hTa, hBa⟩)
    · obtain ⟨U, core, m, hU, h0, hc, hd, hm0, ht, hB, _⟩ :=
        exists_graphConstantTrineDiscTube hq (vertexEvaluationPoint G φ p w)
      simpa only [P, graphVertexDiscFactorPlanes, if_neg hw] using
        (show ∃ (U core : Set W(graphConstantTrinePlanes (vertexEvaluationPoint G φ p w)))
          (m : W(graphConstantTrinePlanes (vertexEvaluationPoint G φ p w)) → ℂ → TrineProduct),
          IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
          m 0 = (fun _ ↦ (vertexEvaluationPoint G φ p w).val) ∧
          TubularChartRealization (I := triangleModel) closedDisc μ (q : ℝ≥0∞) jet
            (ContinuousLinearMap.id ℝ _) W(graphConstantTrinePlanes (vertexEvaluationPoint G φ p w)).subtypeL
            (fun _ ↦ (0 : Fin 0 → ℝ)) U core m ∧
          ∀ x ∈ U, ∀ z : Circle, m x z ∈ triangle from
          ⟨U, core, m, hU, h0, hc, hd, hm0, ht, hB⟩)
  choose U C m hU h0 hc hd hm0 ht hB using hex
  obtain ⟨U₀, core, hU₀, hc₀, hcoreU, hdense, hfactorU, _, htube⟩ :=
    exists_graphDiscPi_tubularRealization hU h0 hc hd ht
  let R := graphVertexRegroupLinear G φ
  let Ψ := graphVertexRegroupDiffeomorph G φ
  let A := graphDiscRegroupDomain (p := (q : ℝ≥0∞)) R (graphDiscPiPlanes P)
  let m₀ : W(graphVertexDiscPlanes G φ v i p) → ℂ → Dart E → UnitSphere :=
    fun x z ↦ Ψ.symm (graphDiscPiMap m (A x) z)
  obtain ⟨hopen, hzero, hsub, hdense'⟩ := graphDiscRegroup_neighbourhood R
    (graphDiscPiPlanes P) hU₀ hc₀ hcoreU hdense
  have hT := graphDiscRegroup_tube R Ψ (graphDiscPiPlanes P) htube
  refine ⟨A ⁻¹' U₀, A ⁻¹' core, m₀, hopen, hzero, hsub, hdense', ?_, hT, ?_,
    graphDiscTube_core_smooth _ hsub hT⟩
  · funext z
    apply Ψ.injective
    rw [show Ψ (m₀ 0 z) = graphDiscPiMap m (A 0) z from Ψ.apply_symm_apply _,
      A.map_zero, graphVertexClassMarkedSection_map, graphVertexRegroup_originalInsertion]
    funext w
    change m w (graphDiscPiDomainEquiv P 0 w) z =
      Function.update (fun u ↦ (vertexEvaluationPoint G φ p u).val) v (b z) w
    rw [(graphDiscPiDomainEquiv P).map_zero]
    change m w 0 z = _
    rw [hm0 w]
    by_cases hw : w = v
    · subst w
      simp only [if_pos rfl, Function.update_same]
    · simp only [if_neg hw, Function.update_of_ne hw]
  · intro x hx z
    apply (G.mem_vertexConstraint_iff_trine φ _).2
    intro w
    have hb : Ψ (m₀ x z) w ∈ triangle := by
      rw [show Ψ (m₀ x z) = graphDiscPiMap m (A x) z from Ψ.apply_symm_apply _]
      exact hB w _ (hfactorU (A x) hx w) z
    have htrine := (trineMomentCoordinates_eq_zero_iff_mem_trine _).1 hb
    convert htrine using 1
    funext j
    fin_cases j <;> rfl

/-- Attach the constructed tubes to every point of the original native
determinant Maslov-two fibre. The representative retains the original
full class and quotient point, with its source mark normalized at one. -/
theorem exists_graphVertexNativeFibreTube [DecidableEq E] (hq : 2 < q)
    (p : G.vertexConstraint)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (JainFirst.Pairwise.mixedStageDiscMaslov G φ none) p) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)),
        ∃ (U core : Set W(planes)) (m : W(planes) → ℂ → Dart E → UnitSphere),
          IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
          m 0 = u.map.val.toFun ∧
          TubularChartRealization (I := Iₛ) closedDisc μ (q : ℝ≥0∞) jet
            (ContinuousLinearMap.id ℝ _) W(planes).subtypeL
            (fun _ ↦ (0 : Fin 0 → ℝ)) U core m ∧
          (∀ x ∈ U, ∀ w : Circle, m x w ∈ G.vertexConstraint) ∧
          ∀ x ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ (m x) closedDisc := by
  rcases a with ⟨⟨B, hμ⟩, ⟨a, ha⟩⟩
  obtain ⟨v, i, rfl⟩ :=
    (JainFirst.Pairwise.GraphCoefficients.graphVertexNativeMaslovTwoClass_has_disc_iff
      G φ B hμ p).1 ⟨a⟩
  let u := graphVertexClassMarkedSection G φ v i p p
  have hquot : (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1
      (graphVertexDiscClass G φ v i p)) = a := by
    apply (graphVertexClassEvaluationHomeomorph G φ v i p).injective
    change u.map.val.eval (u.mark 0) = DiscModuli.eval 0 a
    exact (graphVertexClassMarkedSection_eval G φ v i p p).trans ha.symm
  obtain ⟨U, core, m, hU, h0, hc, hd, hm0, ht, hB, hs⟩ :=
    exists_graphVertexDiscTube G φ hq v i p
  exact ⟨u, hquot, Subtype.ext (graphVertexClassMarkedSection_mark G φ v i p p),
    graphVertexDiscPlanes G φ v i p, U, core, m, hU, h0, hc, hd, hm0, ht, hB, hs⟩

end JainFirst.NativeInterface.V2
