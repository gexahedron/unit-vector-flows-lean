module

public import JainFirst.Unconditional.DiscRightInverse.Carrier
public import JainFirst.Unconditional.DiscRightInverse.Agreement

/-!
# Canonical node evaluation, nodal isomorphism, fixed charts (lane `disc_right_inverse`)

Stronger facts found by the statement referee (`research/agents/disc_right_inverse/referee/
Check.lean`), ported into the lane.

**Abstract bundle.** `nonempty_nodalInverseData_iff`: `NodalInverseData` is exactly the flat data
`Q, Q', K, R` with the four equations and the bound of `nodalPair_rightInverse_norm`.
`matched_injective_of_leftInverse`: the matched operator is injective when `D'` has a left inverse
and `ev` is injective on `ker D`; then `R` is a two-sided inverse and the matched operator is a
continuous linear isomorphism (`NodalInverseData.isomorphism_of_injective`). The bundle feeds the
published splice theorems (`NodalInverseData.feeds_nodal_splice`, `…bound_feeds_splice`).

**1. Canonical node evaluation.** `nodeEvaluation_unique`: a continuous linear map with the defining
property of `nodeEvaluation_spec`, for every element of the source, IS `nodeEvaluation` (the left
inverse chosen in its definition plays no role); the face forms `lowerNodeEvaluation_unique`,
`upperNodeEvaluation_unique`. The base point of every bundle is THE base point over the chord end
(`NodalFaceInverse.centre_eq_lowerBasePoint`, `…_upper…`), so the node evaluation depends only on
the face and the node (`NodalFaceInverse.nodeEvaluation_canonical_lower`, `…_upper`).

**2. The nodal operator is an isomorphism.** `ker D_disc` has dimension `dim L`
(`NodalFaceInverse.finrank_ker_discOperator`), `ev_disc` is injective on it
(`…discEvaluation_injective_ker`), the strip inverse of every bundle is `stripInverse`
(`…stripInverse_eq`), the matched operator is injective (`…matchedOperator_injective`), and
`R` is its inverse on both sides (`…inverse_comp_matchedOperator`). Summary:
`NodalFaceInverse.matched_bijective`.

**3. Fixed charts.** `exists_fixed_charts_common_bound`: one chart per face chosen before the nodes and
kept for every node assignment, and for every assignment one constant bounding `N.nodal.bound`
(hence `inverseNorm`) over the complete face carrier.

Also `DiscFaceChart.exists_reparametrization_fibreRepresentative`: the chart's representative and the
representative `fibreRepresentative a` of the published preglue differ by a disc automorphism (the
only relation between them; nothing is transported along it).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.NativeDiscFacePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Native.Gluing
open JainFirst.Unconditional.DiscResidual JainFirst.Unconditional.DiscFaceIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

/-! ### The abstract bundle -/

section Abstract

variable {E₁ F₁ E₂ F₂ P₁ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup P₁] [NormedSpace ℝ P₁]

/-- `NodalInverseData` is exactly the flat data `Q, Q', K, R` with the four equations and the bound
of `nodalPair_rightInverse_norm`. -/
theorem nonempty_nodalInverseData_iff (D : E₁ →L[ℝ] F₁) (D' : E₂ →L[ℝ] F₂) (ev : E₁ →L[ℝ] P₁)
    (ev' : E₂ →L[ℝ] P₁) :
    Nonempty (NodalInverseData D D' ev ev') ↔
      ∃ (Q : F₁ →L[ℝ] E₁) (Q' : F₂ →L[ℝ] E₂) (K : P₁ →L[ℝ] D.ker)
        (R : (F₁ × F₂) →L[ℝ] (nodeDifference ev ev').ker),
        D.comp Q = ContinuousLinearMap.id ℝ F₁ ∧ D'.comp Q' = ContinuousLinearMap.id ℝ F₂ ∧
        (ev.domRestrict D.ker).comp K = ContinuousLinearMap.id ℝ P₁ ∧
        ((D.prodMap D').domRestrict (nodeDifference ev ev').ker).comp R =
          ContinuousLinearMap.id ℝ (F₁ × F₂) ∧
        ‖R‖ ≤ (1 + ‖K‖ * (‖ev‖ + ‖ev'‖)) * max ‖Q‖ ‖Q'‖ :=
  ⟨fun ⟨N⟩ ↦ ⟨N.discInverse, N.stripInverse, N.lift, N.inverse, N.discInverse_spec,
      N.stripInverse_spec, N.lift_spec, N.inverse_spec, N.inverse_norm⟩,
    fun ⟨Q, Q', Kl, R, hQ, hQ', hK, hR, hn⟩ ↦ ⟨⟨Q, hQ, Q', hQ', Kl, hK, R, hR, hn⟩⟩⟩

/-- The matched operator is injective as soon as `D'` has a left inverse and `ev` is injective on
`ker D`. -/
theorem matched_injective_of_leftInverse (D : E₁ →L[ℝ] F₁) (D' : E₂ →L[ℝ] F₂)
    (ev : E₁ →L[ℝ] P₁) (ev' : E₂ →L[ℝ] P₁) (L' : F₂ →L[ℝ] E₂)
    (hL' : L'.comp D' = ContinuousLinearMap.id ℝ E₂) (hev : Injective (ev.domRestrict D.ker)) :
    Injective ((D.prodMap D').domRestrict (nodeDifference ev ev').ker) := by
  intro p q hpq
  have h1 : D p.val.1 = D q.val.1 := congrArg Prod.fst hpq
  have h2 : D' p.val.2 = D' q.val.2 := congrArg Prod.snd hpq
  have e2 : p.val.2 = q.val.2 := by
    have hp2 : L' (D' p.val.2) = p.val.2 := DFunLike.congr_fun hL' p.val.2
    have hq2 : L' (D' q.val.2) = q.val.2 := DFunLike.congr_fun hL' q.val.2
    rw [← hp2, ← hq2, h2]
  have hp : ev p.val.1 = ev' p.val.2 :=
    (NodalInverseData.mem_matching_iff (ev := ev) (ev' := ev') p.val).1 p.property
  have hq : ev q.val.1 = ev' q.val.2 :=
    (NodalInverseData.mem_matching_iff (ev := ev) (ev' := ev') q.val).1 q.property
  have hk : p.val.1 - q.val.1 ∈ D.ker := by
    change D (p.val.1 - q.val.1) = 0
    rw [map_sub, h1, sub_self]
  have he : ev.domRestrict D.ker ⟨p.val.1 - q.val.1, hk⟩ = ev.domRestrict D.ker 0 := by
    rw [map_zero]
    change ev (p.val.1 - q.val.1) = 0
    rw [map_sub, hp, hq, e2, sub_self]
  have e1 : p.val.1 = q.val.1 := sub_eq_zero.1 (congrArg Subtype.val (hev he))
  exact Subtype.ext (Prod.ext e1 e2)

namespace NodalInverseData

variable {D : E₁ →L[ℝ] F₁} {D' : E₂ →L[ℝ] F₂} {ev : E₁ →L[ℝ] P₁} {ev' : E₂ →L[ℝ] P₁}

/-- If the matched operator is injective, `R` is also its left inverse. -/
theorem inverse_comp_matched_of_injective (N : NodalInverseData D D' ev ev')
    (hinj : Injective ((D.prodMap D').domRestrict (nodeDifference ev ev').ker)) :
    N.inverse.comp ((D.prodMap D').domRestrict (nodeDifference ev ev').ker) =
      ContinuousLinearMap.id ℝ (nodeDifference ev ev').ker := by
  refine ContinuousLinearMap.ext fun x ↦ hinj ?_
  exact DFunLike.congr_fun N.inverse_spec (((D.prodMap D').domRestrict
    (nodeDifference ev ev').ker) x)

/-- **The matched operator is a continuous linear isomorphism with inverse `R`** as soon as it is
injective: bijective, `R` is its inverse on both sides, and it is the underlying map of a continuous
linear equivalence whose inverse is `R`. -/
theorem isomorphism_of_injective (N : NodalInverseData D D' ev ev')
    (hinj : Injective ((D.prodMap D').domRestrict (nodeDifference ev ev').ker)) :
    Bijective ((D.prodMap D').domRestrict (nodeDifference ev ev').ker) ∧
      ((D.prodMap D').domRestrict (nodeDifference ev ev').ker).comp N.inverse =
        ContinuousLinearMap.id ℝ (F₁ × F₂) ∧
      N.inverse.comp ((D.prodMap D').domRestrict (nodeDifference ev ev').ker) =
        ContinuousLinearMap.id ℝ (nodeDifference ev ev').ker ∧
      ∃ e : (nodeDifference ev ev').ker ≃L[ℝ] (F₁ × F₂),
        (e : (nodeDifference ev ev').ker →L[ℝ] (F₁ × F₂)) =
            (D.prodMap D').domRestrict (nodeDifference ev ev').ker ∧
          (e.symm : (F₁ × F₂) →L[ℝ] (nodeDifference ev ev').ker) = N.inverse := by
  have hleft := N.inverse_comp_matched_of_injective hinj
  refine ⟨⟨hinj, N.matched_surjective⟩, N.inverse_spec, hleft, ?_⟩
  exact ⟨ContinuousLinearEquiv.equivOfInverse' _ N.inverse N.inverse_spec hleft, rfl, rfl⟩

variable {Eg Fg : Type*} [NormedAddCommGroup Eg] [NormedSpace ℝ Eg]
  [NormedAddCommGroup Fg] [NormedSpace ℝ Fg] [CompleteSpace Fg]

/-- Every bundle is the input `Q, Q', K` of the published nodal splice theorem
`eventually_exists_uniform_rightInverse_of_nodal_splice`; the output bound is `N.bound`. -/
theorem feeds_nodal_splice (N : NodalInverseData D D' ev ev')
    (T : ℝ → Eg →L[ℝ] Fg) (cut : ℝ → Fg →L[ℝ] (F₁ × F₂))
    (patch : ℝ → (nodeDifference ev ev').ker →L[ℝ] Eg) (merge : ℝ → (F₁ × F₂) →L[ℝ] Fg)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcut : ∀ᶠ t in atTop, ‖cut t‖ ≤ B) (hpatch : ∀ᶠ t in atTop, ‖patch t‖ ≤ A)
    (hpartition : ∀ᶠ t in atTop, (merge t).comp (cut t) = ContinuousLinearMap.id ℝ Fg)
    (herror : Tendsto (fun t ↦ ‖(T t).comp (patch t) - (merge t).comp
      ((D.prodMap D').domRestrict (nodeDifference ev ev').ker)‖) atTop (𝓝 0)) :
    ∀ᶠ t in atTop, ∃ S : Fg →L[ℝ] Eg, (T t).comp S = ContinuousLinearMap.id ℝ Fg ∧
      ‖S‖ ≤ 2 * (A * N.bound * B) := by
  obtain ⟨R, -, -, h⟩ := eventually_exists_uniform_rightInverse_of_nodal_splice D D' ev ev'
    N.discInverse N.stripInverse N.lift N.discInverse_spec N.stripInverse_spec N.lift_spec T cut
    patch merge hA hB hcut hpatch hpartition herror
  exact h

/-- A bound `C` on the stored `‖R‖` feeds the generic splice theorem directly, with the stored `R`. -/
theorem bound_feeds_splice (N : NodalInverseData D D' ev ev') {C : ℝ} (hC : N.inverseNorm ≤ C)
    (T : ℝ → Eg →L[ℝ] Fg) (cut : ℝ → Fg →L[ℝ] (F₁ × F₂))
    (patch : ℝ → (nodeDifference ev ev').ker →L[ℝ] Eg) (merge : ℝ → (F₁ × F₂) →L[ℝ] Fg)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcut : ∀ᶠ t in atTop, ‖cut t‖ ≤ B) (hpatch : ∀ᶠ t in atTop, ‖patch t‖ ≤ A)
    (hpartition : ∀ᶠ t in atTop, (merge t).comp (cut t) = ContinuousLinearMap.id ℝ Fg)
    (herror : Tendsto (fun t ↦ ‖(T t).comp (patch t) - (merge t).comp
      ((D.prodMap D').domRestrict (nodeDifference ev ev').ker)‖) atTop (𝓝 0)) :
    ∀ᶠ t in atTop, ∃ S : Fg →L[ℝ] Eg, (T t).comp S = ContinuousLinearMap.id ℝ Fg ∧
      ‖S‖ ≤ 2 * (A * C * B) := by
  have h := StripGluing.eventually_exists_uniform_rightInverse_of_splice T
    ((D.prodMap D').domRestrict (nodeDifference ev ev').ker) N.inverse cut patch merge hA
    N.inverse_spec hcut hpatch hpartition herror
  filter_upwards [h] with t ht
  obtain ⟨S, hS, hSn⟩ := ht
  refine ⟨S, hS, hSn.trans ?_⟩
  have hR : ‖N.inverse‖ ≤ C := hC
  gcongr

end NodalInverseData

end Abstract

local instance canonicalSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

local instance canonicalStripExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ### Uniqueness of the node evaluation (generic completed section) -/

section Generic

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Pt" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))

variable {axes : Dart E → Vec3} {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}

/-- **Uniqueness of the node evaluation.** Under the hypotheses of `nodeEvaluation_spec`, every
continuous linear map `L` whose image under the tangent map of the embedding at `y` is the inverse
frame of the value at `w`, for every element of the source, IS `nodeEvaluation G φ C B y w hw`. In
particular the left inverse of the tangent map chosen in its definition plays no role. -/
theorem nodeEvaluation_unique (C : CompletedPhysicalSection G φ axes u δ) {B : BraneData Iₛ Pt}
    (hV : B.Valid hω) {y : B.carrier} {w : ℝ × ℝ} (hw : w ∈ Floer.closedStrip)
    {Pl : Submodule ℝ Fibre} (hy : B.embedding y = stripMap (C.chart.map 0) w)
    (hplane : ∀ v, C.chart.frame 0 w v ∈ Pl ↔ B.TangentAt (stripMap (C.chart.map 0) w) v)
    (hval : ∀ x : StripW1p δ C.planes 4, pointValue C.tube w hw x ∈ Pl)
    (L : StripW1p δ C.planes 4 →L[ℝ] B.modelSpace)
    (hL : ∀ x, tangentSpaceCast Iₛ (B.embedding y) (stripMap (C.chart.map 0) w)
        (mfderiv B.model Iₛ B.embedding y (L x)) =
      (C.chart.frame 0 w).symm (C.tube.value x ⟨w, hw⟩)) :
    L = nodeEvaluation G φ C B y w hw := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h2 := nodeEvaluation_spec G φ C hV hw hy hplane hval x
  have hinj : Injective (mfderiv B.model Iₛ B.embedding y) :=
    hV.2.1.isImmersion.mfderiv_injective (by simp) y
  exact hinj ((tangentSpaceCast _ _ _).injective ((hL x).trans h2.symm))

end Generic

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}

local notation "J₀" => potentialProductStructure (Dart E)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "μD" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex

/-! ### The chart's representative and the preglue's representative -/

omit [DecidableEq V] in
/-- The chart's representative (marked at `1`) and the representative `fibreRepresentative a` of the
published preglue differ by a disc automorphism `f` (the only relation between them). -/
theorem DiscFaceChart.exists_reparametrization_fibreRepresentative
    {P : OrdinaryStageFamily G φ axes F aL} {s : Finset E} {z : mixedStageChord G (P.data s) s}
    {upper : Bool} {a : OrdinaryFaceFibre G φ P s z upper}
    (c : DiscFaceChart (faceBrane G φ s upper) J₀ a discExponent) :
    ∃ f : DiscAutomorphism,
      EqOn c.disc.map.val ((fibreRepresentative a).map.val ∘ f.toFun) Floer.closedDisc ∧
        f.toFun (c.disc.mark 0) = (fibreRepresentative a).mark 0 := by
  have h : (Quotient.mk _ c.disc : DiscModuli J₀ 1 a.1.val) =
      Quotient.mk _ (fibreRepresentative a) :=
    c.quotient.trans (fibreRepresentative_quotient a).symm
  obtain ⟨f, hf, hm⟩ := Quotient.exact h
  exact ⟨f, hf, hm 0⟩

/-! ### 1. Canonical base point and node evaluation -/

omit [DecidableEq V] in
/-- **Uniqueness of the lower node evaluation**, for every element of the source. -/
theorem lowerNodeEvaluation_unique (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s)
    (s₀ : ℝ) {y : (B₀).carrier} (hy : (B₀).embedding y = z.val chordStart)
    (L : StripW1p δ (selectedSection G φ P hw hs (chordStationaryStrip (P.data s) z)).planes 4
      →L[ℝ] (B₀).modelSpace)
    (hL : ∀ x, tangentSpaceCast Iₛ ((B₀).embedding y)
        (stripMap ((selectedSection G φ P hw hs (chordStationaryStrip (P.data s) z)).chart.map 0)
          (s₀, 0))
        (mfderiv (B₀).model Iₛ (B₀).embedding y (L x)) =
      ((selectedSection G φ P hw hs (chordStationaryStrip (P.data s) z)).chart.frame 0
          (s₀, 0)).symm
        ((selectedSection G φ P hw hs (chordStationaryStrip (P.data s) z)).tube.value x
          ⟨(s₀, 0), lowerPoint_mem s₀⟩)) :
    L = lowerNodeEvaluation G φ P hw hs z s₀ y := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h2 := lowerNodeEvaluation_spec G φ P hw hs z s₀ hy x
  have hinj := faceBrane_mfderiv_injective G φ s false y
  exact hinj ((tangentSpaceCast _ _ _).injective ((hL x).trans h2.symm))

omit [DecidableEq V] in
/-- **Uniqueness of the upper node evaluation**, for every element of the source. -/
theorem upperNodeEvaluation_unique (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s)
    (s₀ : ℝ) {y : (nativeStageBrane s).carrier}
    (hy : (nativeStageBrane s).embedding y = z.val chordFinish)
    (L : StripW1p δ (selectedSection G φ P hw hs (chordStationaryStrip (P.data s) z)).planes 4
      →L[ℝ] (nativeStageBrane s).modelSpace)
    (hL : ∀ x, tangentSpaceCast Iₛ ((nativeStageBrane s).embedding y)
        (stripMap ((selectedSection G φ P hw hs (chordStationaryStrip (P.data s) z)).chart.map 0)
          (s₀, 1))
        (mfderiv (nativeStageBrane s).model Iₛ (nativeStageBrane s).embedding y (L x)) =
      ((selectedSection G φ P hw hs (chordStationaryStrip (P.data s) z)).chart.frame 0
          (s₀, 1)).symm
        ((selectedSection G φ P hw hs (chordStationaryStrip (P.data s) z)).tube.value x
          ⟨(s₀, 1), upperPoint_mem s₀⟩)) :
    L = upperNodeEvaluation G φ P hw hs z s₀ y := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h2 := upperNodeEvaluation_spec G φ P hw hs z s₀ hy x
  have hinj := faceBrane_mfderiv_injective G φ s true y
  exact hinj ((tangentSpaceCast _ _ _).injective ((hL x).trans h2.symm))

namespace NodalFaceInverse

variable {G φ} {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
  {s : Finset E} {hs : s ≠ ∅} {z : mixedStageChord G (P.data s) s} {upper : Bool}
  {a : OrdinaryFaceFibre G φ P s z upper} {s₀ : ℝ}

/-- The base point of the chosen chart is THE base point over the start of the chord. -/
theorem centre_eq_lowerBasePoint {a : OrdinaryFaceFibre G φ P s z false}
    (N : NodalFaceInverse G φ P hw hs z false a s₀) :
    N.disc.evaluation.centre = lowerBasePoint G φ P z :=
  eq_lowerBasePoint G φ P z N.centre_embedding

/-- The base point of the chosen chart is THE base point over the end of the chord. -/
theorem centre_eq_upperBasePoint {a : OrdinaryFaceFibre G φ P s z true}
    (N : NodalFaceInverse G φ P hw hs z true a s₀) :
    N.disc.evaluation.centre = upperBasePoint G φ P z :=
  eq_upperBasePoint G φ P z N.centre_embedding

/-- Hence `ev_node` of every bundle (lower side) is a function of the face and the node only. -/
theorem nodeEvaluation_canonical_lower {a : OrdinaryFaceFibre G φ P s z false}
    (N : NodalFaceInverse G φ P hw hs z false a s₀) :
    N.nodeEvaluation = lowerNodeEvaluation G φ P hw hs z s₀ (lowerBasePoint G φ P z) := by
  change lowerNodeEvaluation G φ P hw hs z s₀ N.disc.evaluation.centre = _
  rw [N.centre_eq_lowerBasePoint]

/-- Hence `ev_node` of every bundle (upper side) is a function of the face and the node only. -/
theorem nodeEvaluation_canonical_upper {a : OrdinaryFaceFibre G φ P s z true}
    (N : NodalFaceInverse G φ P hw hs z true a s₀) :
    N.nodeEvaluation = upperNodeEvaluation G φ P hw hs z s₀ (upperBasePoint G φ P z) := by
  change upperNodeEvaluation G φ P hw hs z s₀ N.disc.evaluation.centre = _
  rw [N.centre_eq_upperBasePoint]

/-! ### 2. The nodal operator is an isomorphism -/

variable (N : NodalFaceInverse G φ P hw hs z upper a s₀)

omit [DecidableEq V] in
/-- The node-matched operator of the bundle is the matched operator of its `nodal` data. -/
theorem matchedOperator_eq_nodal_matched :
    N.matchedOperator = NodalInverseData.matched (D := N.disc.operator)
      (D' := (faceStripSection G φ P hw hs z).linearization) (ev := N.disc.discEvaluation)
      (ev' := N.nodeEvaluation) :=
  rfl

omit [DecidableEq V] in
/-- Every right inverse of the strip operator in a bundle is `stripInverse` (the two-sided
inverse of the stationary linearization). -/
theorem stripInverse_eq : N.nodal.stripInverse = stripInverse G φ P hw hs z := by
  have h1 : (faceStripSection G φ P hw hs z).linearization.comp N.nodal.stripInverse =
      ContinuousLinearMap.id ℝ _ := N.nodal.stripInverse_spec
  have h2 : (stripInverse G φ P hw hs z).comp (faceStripSection G φ P hw hs z).linearization =
      ContinuousLinearMap.id ℝ _ := (stripInverse_spec G φ P hw hs z).2
  calc N.nodal.stripInverse
      = ((stripInverse G φ P hw hs z).comp (faceStripSection G φ P hw hs z).linearization).comp
          N.nodal.stripInverse := by rw [h2, ContinuousLinearMap.id_comp]
    _ = (stripInverse G φ P hw hs z).comp
          ((faceStripSection G φ P hw hs z).linearization.comp N.nodal.stripInverse) := rfl
    _ = stripInverse G φ P hw hs z := by rw [h1, ContinuousLinearMap.comp_id]

omit [DecidableEq V] in
/-- The kernel of the disc operator has dimension `dim L` (onto, index `dim L`). -/
theorem finrank_ker_discOperator :
    Module.finrank ℝ N.disc.operator.ker = Module.finrank ℝ (faceBrane G φ s upper).modelSpace :=
  (ContinuousLinearMap.finrank_ker_eq_iff_index_eq N.disc.operator
    N.disc.operator_surjective).2 N.disc.operator_index

omit [DecidableEq V] in
/-- The disc evaluation is injective on the kernel of the disc operator. -/
theorem discEvaluation_injective_ker :
    Injective (N.disc.discEvaluation.domRestrict N.disc.operator.ker) := by
  have hdim := N.finrank_ker_discOperator
  have hsurj := N.disc.discEvaluation_surjective_ker
  have : FiniteDimensional ℝ N.disc.operator.ker := N.disc.operator_isFredholm.finite_ker
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (N.disc.discEvaluation.domRestrict N.disc.operator.ker).toLinearMap) hdim).2 hsurj

omit [DecidableEq V] in
/-- **The node-matched operator is injective.** -/
theorem matchedOperator_injective : Injective N.matchedOperator :=
  matched_injective_of_leftInverse N.disc.operator (faceStripSection G φ P hw hs z).linearization
    N.disc.discEvaluation N.nodeEvaluation (stripInverse G φ P hw hs z)
    (stripInverse_spec G φ P hw hs z).2 N.discEvaluation_injective_ker

omit [DecidableEq V] in
/-- `R` is also a left inverse of the matched operator. -/
theorem inverse_comp_matchedOperator :
    N.inverse.comp N.matchedOperator = ContinuousLinearMap.id ℝ _ :=
  N.nodal.inverse_comp_matched_of_injective N.matchedOperator_injective

omit [DecidableEq V] in
/-- **The nodal operator is an isomorphism.** For every bundle, the node-matched operator
`N.matchedOperator` (`= NodalInverseData.matched` of `N.nodal`) is bijective, `N.nodal.inverse` is
its inverse on both sides, and it is the underlying map of a continuous linear equivalence whose
inverse is `N.nodal.inverse`. -/
theorem matched_bijective :
    Bijective N.matchedOperator ∧
      N.matchedOperator.comp N.nodal.inverse =
        ContinuousLinearMap.id ℝ (Lp Fibre discExponent μD × StripLp (E := Fibre) 4) ∧
      N.nodal.inverse.comp N.matchedOperator =
        ContinuousLinearMap.id ℝ (nodeDifference N.disc.discEvaluation N.nodeEvaluation).ker ∧
      ∃ e : (nodeDifference N.disc.discEvaluation N.nodeEvaluation).ker ≃L[ℝ]
          (Lp Fibre discExponent μD × StripLp (E := Fibre) 4),
        (e : (nodeDifference N.disc.discEvaluation N.nodeEvaluation).ker →L[ℝ]
            (Lp Fibre discExponent μD × StripLp (E := Fibre) 4)) = N.matchedOperator ∧
          (e.symm : (Lp Fibre discExponent μD × StripLp (E := Fibre) 4) →L[ℝ]
            (nodeDifference N.disc.discEvaluation N.nodeEvaluation).ker) = N.nodal.inverse :=
  N.nodal.isomorphism_of_injective N.matchedOperator_injective

end NodalFaceInverse

/-! ### 3. Fixed charts -/

/-- **(D3, fixed charts)** One chart per face, chosen BEFORE the nodes and kept for every node
assignment, and for every assignment one constant bounding the explicit splice bound
`N.nodal.bound` (hence `‖R‖ = inverseNorm`) over the complete face carrier, with the bundle at each
face built on that fixed chart. -/
theorem exists_fixed_charts_common_bound (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅) :
    ∃ chart : ∀ c : OrdinaryFaceCarrier P s,
        DiscFaceChart (faceBrane G φ s c.2.1) J₀ c.2.2 discExponent,
      ∀ node : OrdinaryFaceCarrier P s → ℝ,
        ∃ (C : ℝ) (data : ∀ c : OrdinaryFaceCarrier P s,
            NodalFaceInverse G φ P hw hs c.1 c.2.1 c.2.2 (node c)),
          0 ≤ C ∧ ∀ c, (data c).disc = chart c ∧ (data c).nodal.bound ≤ C ∧
            (data c).inverseNorm ≤ C := by
  have := finite_ordinaryFaceCarrier (P := P) s
  let chart : ∀ c : OrdinaryFaceCarrier P s,
      DiscFaceChart (faceBrane G φ s c.2.1) J₀ c.2.2 discExponent := fun c ↦
    Classical.choice (nonempty_discFaceChart_face G φ P s c.1 c.2.1 c.2.2 (q := 4) (by norm_num))
  refine ⟨chart, fun node ↦ ?_⟩
  have hex : ∀ c : OrdinaryFaceCarrier P s,
      ∃ N : NodalFaceInverse G φ P hw hs c.1 c.2.1 c.2.2 (node c), N.disc = chart c :=
    fun c ↦ DiscFaceChart.exists_nodalFaceInverse G φ P hw hs c.1 c.2.1 c.2.2 (node c) (chart c)
  choose data hdata using hex
  obtain ⟨M, hM⟩ := (Set.finite_range fun c ↦ (data c).nodal.bound).bddAbove
  refine ⟨max M 0, data, le_max_right M 0, fun c ↦ ⟨hdata c, ?_, ?_⟩⟩
  · exact (hM ⟨c, rfl⟩).trans (le_max_left M 0)
  · exact ((data c).nodal.inverseNorm_le_bound).trans ((hM ⟨c, rfl⟩).trans (le_max_left M 0))

end JainFirst.Unconditional.DiscRightInverse
