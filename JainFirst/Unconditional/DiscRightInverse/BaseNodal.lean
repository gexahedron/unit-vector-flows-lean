module

public import JainFirst.Unconditional.DiscRightInverse.NodalRegular
public import JainFirst.Unconditional.DiscRightInverse.BaseStrip

/-!
# The nodal inverse of every disc face of the base stage `∅` (lane `disc_right_inverse`, D6)

The base stage `P(∅)` of a member `P` has no selected section. Its retained objects are a choice
`Q` of retained base product charts with `hQ : RetainedBaseRelativeEvidence G φ F aL P Q` (the
allowed hypotheses). A disc face of `P(∅)` is a chord `z`, a side `upper` and an element
`a : OrdinaryFaceFibre G φ P ∅ z upper`.

* Disc side: the part-1 packaged chart `DiscFaceChart (faceBrane G φ ∅ upper) J₀ a discExponent`
  (`nonempty_discFaceChart_face` has no `s ≠ ∅` hypothesis; `faceBrane G φ ∅ false` is the vertex
  brane and `faceBrane G φ ∅ true = nativeStageBrane ∅`).
* Strip side (Agent S): the regular chart `baseStationaryChart G φ Q hQ z` (chart `Qz.chart`, centre
  `Qz.center`), its invertible derivative, and its node evaluations
  (`baseFaceNodeEvaluation`: lower at `(s₀, 0)`, upper at `(s₀, 1)`), read in the SAME brane chart
  at the SAME base point `disc.evaluation.centre`.

`BaseNodalFaceInverse P Q hQ z upper a s₀` bundles the chosen disc chart and
`NodalInverseData` of these actual operators. Proved:
(T1) `nonempty_baseNodalFaceInverse`; `DiscFaceChart.exists_baseNodalFaceInverse` (on a given chart);
(T2) `BaseNodalFaceInverse.matched_bijective`;
(T3) `BaseNodalFaceInverse.discEvaluation_eq_nodeEvaluation_iff` (the matching condition is the
     equality of the two physical tangent vectors at the node), `…nodeEvaluation_canonical_lower/
     upper` (the base point is THE base point over the chord end) and the uniqueness
     `StationaryRegularChart.lower/upperNodeEvaluation_unique_spec` (NodalRegular.lean);
(T4) `exists_fixed_charts_common_bound_base`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.NativeDiscFacePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Native.Gluing
open JainFirst.Unconditional.DiscResidual JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance baseNodalSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

local instance baseNodalExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}

local notation "J₀" => potentialProductStructure (Dart E)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "μD" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex

/-- **The node evaluation of the side `upper` at the base stage** (Agent S): the lower or upper
node evaluation of the regular chart `baseStationaryChart G φ Q hQ z` at `(s₀, 0)` / `(s₀, 1)`,
read in the brane chart at `y`. -/
def baseFaceNodeEvaluation (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q) (z : mixedStageChord G (P.data ∅) ∅)
    (s₀ : ℝ) : (upper : Bool) → (y : (faceBrane G φ ∅ upper).carrier) →
      StripW1p δ (baseStationaryChart G φ Q hQ z).chart.planes 4 →L[ℝ]
        (faceBrane G φ ∅ upper).modelSpace
  | false, y => (baseStationaryChart G φ Q hQ z).lowerNodeEvaluation s₀ y
  | true, y => (baseStationaryChart G φ Q hQ z).upperNodeEvaluation s₀ y

/-- **The nodal inverse of a disc face of the base stage**: the chosen disc chart of `a` and the
nodal inverse data (`Q_disc`, `Q_strip`, `K`, `R`, equations, bound) of the ACTUAL operators:
`D_disc = disc.operator`, `D_strip = (baseStationaryChart G φ Q hQ z).derivative` (the full derivative
of `Qz.chart.sectionMap` at `Qz.center`), `ev_disc = disc.discEvaluation`, and `ev_node` the node
evaluation of the side at `s₀` at the base point `disc.evaluation.centre`. -/
structure BaseNodalFaceInverse (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q) (z : mixedStageChord G (P.data ∅) ∅)
    (upper : Bool) (a : OrdinaryFaceFibre G φ P ∅ z upper) (s₀ : ℝ) where
  /-- The chosen disc chart of `a`. -/
  disc : DiscFaceChart (faceBrane G φ ∅ upper) J₀ a discExponent
  /-- `Q_disc`, `Q_strip`, `K`, `R` for the actual operators and evaluations. -/
  nodal : NodalInverseData disc.operator (baseStationaryChart G φ Q hQ z).derivative
    disc.discEvaluation (baseFaceNodeEvaluation G φ P Q hQ z s₀ upper disc.evaluation.centre)

variable {G φ}
variable {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  {Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
    RetainedBaseProductChoice G φ F aL P δ i o u}
  {hQ : RetainedBaseRelativeEvidence G φ F aL P Q} {z : mixedStageChord G (P.data ∅) ∅}

/-- The disc evaluation of a packaged graph chart vanishes on no nonzero element of the disc kernel
(onto of index `dim L`, evaluation onto on the kernel). -/
theorem DiscFaceChart.discEvaluation_eq_zero_ker {s : Finset E}
    {z' : mixedStageChord G (P.data s) s} {upper : Bool} {a : OrdinaryFaceFibre G φ P s z' upper}
    (c : DiscFaceChart (faceBrane G φ s upper) J₀ a discExponent) :
    ∀ x : c.source, c.operator x = 0 → c.discEvaluation x = 0 → x = 0 :=
  eq_zero_of_kernel_of_index c.operator c.discEvaluation c.operator_isFredholm
    c.operator_surjective c.operator_index c.discEvaluation_kernel_onto

variable (G φ) in
/-- (T1) The nodal inverse of a base-stage face on a GIVEN disc chart (the chart is kept). -/
theorem DiscFaceChart.exists_baseNodalFaceInverse (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q) (z : mixedStageChord G (P.data ∅) ∅)
    (upper : Bool) (a : OrdinaryFaceFibre G φ P ∅ z upper) (s₀ : ℝ)
    (c : DiscFaceChart (faceBrane G φ ∅ upper) J₀ a discExponent) :
    ∃ N : BaseNodalFaceInverse G φ P Q hQ z upper a s₀, N.disc = c := by
  obtain ⟨N, -⟩ := exists_nodalInverseData_regularChart (baseStationaryChart G φ Q hQ z)
    c.operator c.discEvaluation (baseFaceNodeEvaluation G φ P Q hQ z s₀ upper c.evaluation.centre)
    c.operator_isFredholm c.operator_surjective c.discEvaluation_kernel_onto
  exact ⟨⟨c, N⟩, rfl⟩

variable (G φ) in
/-- **(T1) Every disc face of the base stage has its nodal inverse**, at every node. -/
theorem nonempty_baseNodalFaceInverse (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q) (z : mixedStageChord G (P.data ∅) ∅)
    (upper : Bool) (a : OrdinaryFaceFibre G φ P ∅ z upper) (s₀ : ℝ) :
    Nonempty (BaseNodalFaceInverse G φ P Q hQ z upper a s₀) := by
  obtain ⟨c⟩ := nonempty_discFaceChart_face G φ P ∅ z upper a (q := 4) (by norm_num)
  obtain ⟨N, -⟩ := DiscFaceChart.exists_baseNodalFaceInverse G φ P Q hQ z upper a s₀ c
  exact ⟨N⟩

namespace BaseNodalFaceInverse

variable {upper : Bool} {a : OrdinaryFaceFibre G φ P ∅ z upper} {s₀ : ℝ}
  (N : BaseNodalFaceInverse G φ P Q hQ z upper a s₀)

/-- `ev_node` of the bundle, at the base point of its disc chart. -/
abbrev nodeEvaluation :=
  baseFaceNodeEvaluation G φ P Q hQ z s₀ upper N.disc.evaluation.centre

/-- The actual node-matched operator `(D_disc ⊕ D_strip)` on `{ev_disc ξ = ev_node η}`. -/
abbrev matchedOperator :=
  (N.disc.operator.prodMap (baseStationaryChart G φ Q hQ z).derivative).domRestrict
    (nodeDifference N.disc.discEvaluation N.nodeEvaluation).ker

/-- **(T2) The base-stage nodal operator is an isomorphism**: bijective, `N.nodal.inverse` is its
inverse on both sides, and it underlies a continuous linear equivalence with inverse
`N.nodal.inverse`. -/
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
  N.nodal.isomorphism_regularChart (baseStationaryChart G φ Q hQ z)
    N.disc.discEvaluation_eq_zero_ker

/-- The strip inverse of every bundle is the inverse of the strip operator. -/
theorem stripInverse_eq : N.nodal.stripInverse = (baseStationaryChart G φ Q hQ z).inverse := by
  have h1 : (baseStationaryChart G φ Q hQ z).derivative.comp N.nodal.stripInverse =
      ContinuousLinearMap.id ℝ _ := N.nodal.stripInverse_spec
  have h2 := (baseStationaryChart G φ Q hQ z).inverse_spec.2
  calc N.nodal.stripInverse
      = ((baseStationaryChart G φ Q hQ z).inverse.comp
          (baseStationaryChart G φ Q hQ z).derivative).comp N.nodal.stripInverse := by
        rw [h2, ContinuousLinearMap.id_comp]
    _ = (baseStationaryChart G φ Q hQ z).inverse.comp
          ((baseStationaryChart G φ Q hQ z).derivative.comp N.nodal.stripInverse) := rfl
    _ = (baseStationaryChart G φ Q hQ z).inverse := by rw [h1, ContinuousLinearMap.comp_id]

/-- The base point of the bundle lies over the end of the chord on the side. -/
theorem centre_embedding :
    (faceBrane G φ ∅ upper).embedding N.disc.evaluation.centre = z.val (sideEndpoint upper) :=
  N.disc.centre_embedding

end BaseNodalFaceInverse

/-- **(T3) The base point is canonical (lower side)**: the centre of the chart is THE base point
over the start of the chord, so `ev_node` depends only on the face and the node. -/
theorem BaseNodalFaceInverse.nodeEvaluation_canonical_lower {a : OrdinaryFaceFibre G φ P ∅ z false}
    {s₀ : ℝ} (N : BaseNodalFaceInverse G φ P Q hQ z false a s₀) :
    N.disc.evaluation.centre = lowerBasePoint G φ P z ∧
      N.nodeEvaluation =
        (baseStationaryChart G φ Q hQ z).lowerNodeEvaluation s₀ (lowerBasePoint G φ P z) := by
  have h := eq_lowerBasePoint G φ P z N.centre_embedding
  refine ⟨h, ?_⟩
  change (baseStationaryChart G φ Q hQ z).lowerNodeEvaluation s₀ N.disc.evaluation.centre = _
  rw [h]

/-- **(T3) The base point is canonical (upper side).** -/
theorem BaseNodalFaceInverse.nodeEvaluation_canonical_upper {a : OrdinaryFaceFibre G φ P ∅ z true}
    {s₀ : ℝ} (N : BaseNodalFaceInverse G φ P Q hQ z true a s₀) :
    N.disc.evaluation.centre = upperBasePoint G φ P z ∧
      N.nodeEvaluation =
        (baseStationaryChart G φ Q hQ z).upperNodeEvaluation s₀ (upperBasePoint G φ P z) := by
  have h := eq_upperBasePoint G φ P z N.centre_embedding
  refine ⟨h, ?_⟩
  change (baseStationaryChart G φ Q hQ z).upperNodeEvaluation s₀ N.disc.evaluation.centre = _
  rw [h]

/-- **(T3) The matching condition is the physical node condition.** For a smooth disc variation
`ξ` (weighted jet `v` in the marked slice) and a smooth strip variation `η` (weighted jet `x`),
`ev_disc v = ev_node x` iff the tangent vector `(frame_disc 0 1)⁻¹ (ξ 1)` of the disc variation at
the mark equals the tangent vector `(frame_strip centre node)⁻¹ (η node)` of the strip variation at
the node `(s₀, sideTime upper)` of the retained base chart at its centre. -/
theorem BaseNodalFaceInverse.discEvaluation_eq_nodeEvaluation_iff {upper : Bool}
    {a : OrdinaryFaceFibre G φ P ∅ z upper} {s₀ : ℝ}
    (N : BaseNodalFaceInverse G φ P Q hQ z upper a s₀)
    (v : N.disc.source) (ξ : ℂ → Fibre) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedDisc)
    (hv : (v.val.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[μD]
      surfaceJet compactDiscNorm Floer.closedDisc ξ)
    (x : StripW1p δ (baseStationaryChart G φ Q hQ z).chart.planes 4) (η : ℝ × ℝ → Fibre)
    (hη : ContDiffOn ℝ ∞ η Floer.closedStrip)
    (hx : (x.val : ℝ × ℝ → Fibre × Fibre × Fibre) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ η) :
    N.disc.discEvaluation v = N.nodeEvaluation x ↔
      tangentSpaceCastModel Iₛ (N.disc.marked.map 0 1) ((N.disc.marked.frame 0 1).symm (ξ 1)) =
        tangentSpaceCastModel Iₛ
          (stripMap ((baseStationaryChart G φ Q hQ z).chart.map
            (baseStationaryChart G φ Q hQ z).centre) (s₀, sideTime upper))
          (((baseStationaryChart G φ Q hQ z).chart.frame (baseStationaryChart G φ Q hQ z).centre
            (s₀, sideTime upper)).symm (η (s₀, sideTime upper))) := by
  have hinj := faceBrane_mfderiv_injective G φ ∅ upper N.disc.evaluation.centre
  have hD := N.disc.discEvaluation_reading_face G φ v ξ hξ hv
  have hy := N.disc.centre_embedding_face G φ
  cases upper
  · have hy' : (B₀).embedding N.disc.evaluation.centre =
        stripMap ((baseStationaryChart G φ Q hQ z).chart.map
          (baseStationaryChart G φ Q hQ z).centre) (s₀, 0) :=
      hy.trans (baseStationary_endpoint_lower G φ Q z s₀).symm
    have hS := lowerChartNodeEvaluation_smooth (baseStationaryChart G φ Q hQ z).realized
      (baseStationaryChart G φ Q hQ z).centre_mem (vertexBrane_valid G φ) s₀ hy' η x hη hx
    have e1 : tangentSpaceCastModel Iₛ (N.disc.marked.map 0 1)
        ((N.disc.marked.frame 0 1).symm (ξ 1)) =
        (mfderiv (faceBrane G φ ∅ false).model Iₛ (faceBrane G φ ∅ false).embedding
          N.disc.evaluation.centre (N.disc.discEvaluation v) : Fibre) := hD.symm
    have e2 : tangentSpaceCastModel Iₛ
        (stripMap ((baseStationaryChart G φ Q hQ z).chart.map
          (baseStationaryChart G φ Q hQ z).centre) (s₀, sideTime false))
        (((baseStationaryChart G φ Q hQ z).chart.frame (baseStationaryChart G φ Q hQ z).centre
          (s₀, sideTime false)).symm (η (s₀, sideTime false))) =
        (mfderiv (faceBrane G φ ∅ false).model Iₛ (faceBrane G φ ∅ false).embedding
          N.disc.evaluation.centre (N.nodeEvaluation x) : Fibre) := hS.symm
    constructor
    · intro h
      exact e1.trans ((congrArg (mfderiv (faceBrane G φ ∅ false).model Iₛ
        (faceBrane G φ ∅ false).embedding N.disc.evaluation.centre) h).trans e2.symm)
    · intro h
      exact hinj (e1.symm.trans (h.trans e2))
  · have hy' : (nativeStageBrane (∅ : Finset E)).embedding N.disc.evaluation.centre =
        stripMap ((baseStationaryChart G φ Q hQ z).chart.map
          (baseStationaryChart G φ Q hQ z).centre) (s₀, 1) :=
      hy.trans (baseStationary_endpoint_upper G φ Q z s₀).symm
    have hS := upperChartNodeEvaluation_smooth (baseStationaryChart G φ Q hQ z).realized
      (baseStationaryChart G φ Q hQ z).centre_mem (nativeStageBrane_valid ∅) s₀ hy' η x hη hx
    have e1 : tangentSpaceCastModel Iₛ (N.disc.marked.map 0 1)
        ((N.disc.marked.frame 0 1).symm (ξ 1)) =
        (mfderiv (faceBrane G φ ∅ true).model Iₛ (faceBrane G φ ∅ true).embedding
          N.disc.evaluation.centre (N.disc.discEvaluation v) : Fibre) := hD.symm
    have e2 : tangentSpaceCastModel Iₛ
        (stripMap ((baseStationaryChart G φ Q hQ z).chart.map
          (baseStationaryChart G φ Q hQ z).centre) (s₀, sideTime true))
        (((baseStationaryChart G φ Q hQ z).chart.frame (baseStationaryChart G φ Q hQ z).centre
          (s₀, sideTime true)).symm (η (s₀, sideTime true))) =
        (mfderiv (faceBrane G φ ∅ true).model Iₛ (faceBrane G φ ∅ true).embedding
          N.disc.evaluation.centre (N.nodeEvaluation x) : Fibre) := hS.symm
    constructor
    · intro h
      exact e1.trans ((congrArg (mfderiv (faceBrane G φ ∅ true).model Iₛ
        (faceBrane G φ ∅ true).embedding N.disc.evaluation.centre) h).trans e2.symm)
    · intro h
      exact hinj (e1.symm.trans (h.trans e2))

/-- **(T3) Uniqueness of the node evaluation (lower side)**, for every element of the source: a
continuous linear map with the defining property of the node evaluation at the base point of the
bundle IS the bundle's node evaluation. -/
theorem BaseNodalFaceInverse.nodeEvaluation_unique_lower {a : OrdinaryFaceFibre G φ P ∅ z false}
    {s₀ : ℝ} (N : BaseNodalFaceInverse G φ P Q hQ z false a s₀)
    (L : StripW1p δ (baseStationaryChart G φ Q hQ z).chart.planes 4 →L[ℝ] (B₀).modelSpace)
    (hL : ∀ x, tangentSpaceCast Iₛ ((B₀).embedding N.disc.evaluation.centre)
        (stripMap ((baseStationaryChart G φ Q hQ z).chart.map
          (baseStationaryChart G φ Q hQ z).centre) (s₀, 0))
        (mfderiv (B₀).model Iₛ (B₀).embedding N.disc.evaluation.centre (L x)) =
      ((baseStationaryChart G φ Q hQ z).chart.frame (baseStationaryChart G φ Q hQ z).centre
          (s₀, 0)).symm
        (stripPointValue δ (baseStationaryChart G φ Q hQ z).chart.planes (s₀, 0)
          (lowerPoint_mem s₀) x)) :
    L = N.nodeEvaluation :=
  (baseStationaryChart G φ Q hQ z).lowerNodeEvaluation_unique_spec (vertexBrane_valid G φ) s₀
    (N.centre_embedding.trans (baseStationary_endpoint_lower G φ Q z s₀).symm) L hL

/-- **(T3) Uniqueness of the node evaluation (upper side)**, for every element of the source. -/
theorem BaseNodalFaceInverse.nodeEvaluation_unique_upper {a : OrdinaryFaceFibre G φ P ∅ z true}
    {s₀ : ℝ} (N : BaseNodalFaceInverse G φ P Q hQ z true a s₀)
    (L : StripW1p δ (baseStationaryChart G φ Q hQ z).chart.planes 4 →L[ℝ]
      (nativeStageBrane (∅ : Finset E)).modelSpace)
    (hL : ∀ x, tangentSpaceCast Iₛ ((nativeStageBrane (∅ : Finset E)).embedding
          N.disc.evaluation.centre)
        (stripMap ((baseStationaryChart G φ Q hQ z).chart.map
          (baseStationaryChart G φ Q hQ z).centre) (s₀, 1))
        (mfderiv (nativeStageBrane (∅ : Finset E)).model Iₛ
          (nativeStageBrane (∅ : Finset E)).embedding N.disc.evaluation.centre (L x)) =
      ((baseStationaryChart G φ Q hQ z).chart.frame (baseStationaryChart G φ Q hQ z).centre
          (s₀, 1)).symm
        (stripPointValue δ (baseStationaryChart G φ Q hQ z).chart.planes (s₀, 1)
          (upperPoint_mem s₀) x)) :
    L = N.nodeEvaluation :=
  (baseStationaryChart G φ Q hQ z).upperNodeEvaluation_unique_spec (nativeStageBrane_valid ∅) s₀
    (N.centre_embedding.trans (baseStationary_endpoint_upper G φ Q z s₀).symm) L hL

variable (G φ) in
/-- **(T4) Fixed charts at the base stage.** One disc chart per face of the complete carrier
`OrdinaryFaceCarrier P ∅`, chosen BEFORE the nodes and kept for every node assignment, and for every
assignment one constant bounding the explicit bound `N.nodal.bound` (hence `‖R‖ = inverseNorm`). -/
theorem exists_fixed_charts_common_bound_base (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q) :
    ∃ chart : ∀ c : OrdinaryFaceCarrier P ∅,
        DiscFaceChart (faceBrane G φ ∅ c.2.1) J₀ c.2.2 discExponent,
      ∀ node : OrdinaryFaceCarrier P ∅ → ℝ,
        ∃ (C : ℝ) (data : ∀ c : OrdinaryFaceCarrier P ∅,
            BaseNodalFaceInverse G φ P Q hQ c.1 c.2.1 c.2.2 (node c)),
          0 ≤ C ∧ ∀ c, (data c).disc = chart c ∧ (data c).nodal.bound ≤ C ∧
            (data c).nodal.inverseNorm ≤ C := by
  have := finite_ordinaryFaceCarrier (P := P) ∅
  let chart : ∀ c : OrdinaryFaceCarrier P ∅,
      DiscFaceChart (faceBrane G φ ∅ c.2.1) J₀ c.2.2 discExponent := fun c ↦
    Classical.choice (nonempty_discFaceChart_face G φ P ∅ c.1 c.2.1 c.2.2 (q := 4) (by norm_num))
  refine ⟨chart, fun node ↦ ?_⟩
  have hex : ∀ c : OrdinaryFaceCarrier P ∅,
      ∃ N : BaseNodalFaceInverse G φ P Q hQ c.1 c.2.1 c.2.2 (node c), N.disc = chart c :=
    fun c ↦ DiscFaceChart.exists_baseNodalFaceInverse G φ P Q hQ c.1 c.2.1 c.2.2 (node c) (chart c)
  choose data hdata using hex
  obtain ⟨M, hM⟩ := (Set.finite_range fun c ↦ (data c).nodal.bound).bddAbove
  refine ⟨max M 0, data, le_max_right M 0, fun c ↦ ⟨hdata c, ?_, ?_⟩⟩
  · exact (hM ⟨c, rfl⟩).trans (le_max_left M 0)
  · exact ((data c).nodal.inverseNorm_le_bound).trans ((hM ⟨c, rfl⟩).trans (le_max_left M 0))

end JainFirst.Unconditional.DiscRightInverse
