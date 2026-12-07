module

public import JainFirst.Unconditional.DiscRightInverse.NodalRegular
public import JainFirst.Unconditional.DiscRightInverse.TrineDisc
public import JainFirst.Unconditional.DiscRightInverse.TrineStrip

/-!
# The nodal inverse of every disc face of the local trine datum `S` (lane `disc_right_inverse`, D6)

`S = F.data aL`. The allowed hypothesis is the pair acceptance
`hAcc : PairRegularityAcceptance (F.data aL) … (trineArcBrane false) (trineArcBrane true) 4 δ …`
(a field of the original local packet). A disc face is a chord `x`, a side `upper` and an element
`b : TrineFaceFibre F aL x upper`.

* Disc side: the packaged chart `TrineFaceChart F aL b` (`TrineDisc.lean`): one choice of the
  witnesses of the published trine / torus endpoint contracts at the exponent `4`.
* Strip side (Agent S): the ONE chosen regular chart `trineStationaryChart hAcc x` of the stationary
  strip at `x` (kept, the same for every face at `x`), its invertible derivative and its node
  evaluations (`trineFaceNodeEvaluation`), read in the SAME brane chart `trineArcBrane upper` at the
  SAME base point `disc.data.centre`.

`TrineNodalFaceInverse hAcc x upper b s₀` bundles the chosen disc chart and `NodalInverseData` of
these actual operators. Proved: (T1) `nonempty_trineNodalFaceInverse`; (T2)
`TrineNodalFaceInverse.matched_bijective`; (T3) `…discEvaluation_eq_nodeEvaluation_iff`,
`…nodeEvaluation_canonical_lower/upper` and the uniqueness
`StationaryRegularChart.lower/upperNodeEvaluation_unique_spec`; (T4)
`exists_fixed_charts_common_bound_trine` (complete carrier `TrineFaceCarrier F aL`, finite for
`0 < εL < π`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.NativeDiscFacePreglue JainFirst.Analysis JainFirst.Native.Gluing
open JainFirst.Unconditional.DiscResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance trineNodalExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre₃" =>
  (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
local notation "μD" => surfaceMeasure compactDiscNorm Floer.openDisc

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters} {δ : ℝ}
  {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}

/-- **The node evaluation of the side `upper` for `S`** (Agent S): the lower or upper node
evaluation of the chosen regular chart `trineStationaryChart hAcc x` at `(s₀, 0)` / `(s₀, 1)`, read
in the brane chart of `trineArcBrane upper` at `y`. -/
def trineFaceNodeEvaluation
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    (x : HamiltonianChord (F.data aL) globalTrine globalEquators) (s₀ : ℝ) :
    (upper : Bool) → (y : (trineArcBrane upper).carrier) →
      StripW1p δ (trineStationaryChart hAcc x).chart.planes 4 →L[ℝ] (trineArcBrane upper).modelSpace
  | false, y => (trineStationaryChart hAcc x).lowerNodeEvaluation s₀ y
  | true, y => (trineStationaryChart hAcc x).upperNodeEvaluation s₀ y

/-- **The nodal inverse of a disc face of `S`**: the chosen disc chart of `b` and the nodal inverse
data of the ACTUAL operators: `D_disc = (fderiv ℝ disc.data.residual 0) ∘ slice.ker.subtypeL`,
`D_strip = (trineStationaryChart hAcc x).derivative`, `ev_disc = fderiv ℝ disc.data.evaluation 0`,
`ev_node` the node evaluation of the side at `s₀` at the base point `disc.data.centre`. -/
structure TrineNodalFaceInverse
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    (x : HamiltonianChord (F.data aL) globalTrine globalEquators) (upper : Bool)
    (b : TrineFaceFibre F aL x upper) (s₀ : ℝ) where
  /-- The chosen disc chart of `b`. -/
  disc : TrineFaceChart F aL b
  /-- `Q_disc`, `Q_strip`, `K`, `R` for the actual operators and evaluations. -/
  nodal : NodalInverseData ((fderiv ℝ disc.data.residual 0).comp disc.data.slice.ker.subtypeL)
    (trineStationaryChart hAcc x).derivative (fderiv ℝ disc.data.evaluation 0)
    (trineFaceNodeEvaluation hAcc x s₀ upper disc.data.centre)

variable {hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
  (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap}

/-- (T1) The nodal inverse of a trine face on a GIVEN disc chart (the chart is kept). -/
theorem TrineFaceChart.exists_trineNodalFaceInverse
    {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {upper : Bool}
    {b : TrineFaceFibre F aL x upper} (s₀ : ℝ) (c : TrineFaceChart F aL b) :
    ∃ N : TrineNodalFaceInverse hAcc x upper b s₀, N.disc = c := by
  obtain ⟨N, -⟩ := exists_nodalInverseData_regularChart (trineStationaryChart hAcc x)
    ((fderiv ℝ c.data.residual 0).comp c.data.slice.ker.subtypeL) (fderiv ℝ c.data.evaluation 0)
    (trineFaceNodeEvaluation hAcc x s₀ upper c.data.centre)
    c.data.sliced_fredholm c.data.sliced_surjective c.data.kernel_onto
  exact ⟨⟨c, N⟩, rfl⟩

variable (hAcc) in
/-- **(T1) Every disc face of `S` has its nodal inverse**, at every node. -/
theorem nonempty_trineNodalFaceInverse
    (x : HamiltonianChord (F.data aL) globalTrine globalEquators) (upper : Bool)
    (b : TrineFaceFibre F aL x upper) (s₀ : ℝ) :
    Nonempty (TrineNodalFaceInverse hAcc x upper b s₀) := by
  obtain ⟨c⟩ := nonempty_trineFaceChart F aL x upper b
  obtain ⟨N, -⟩ := c.exists_trineNodalFaceInverse (hAcc := hAcc) s₀
  exact ⟨N⟩

namespace TrineNodalFaceInverse

variable {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {upper : Bool}
  {b : TrineFaceFibre F aL x upper} {s₀ : ℝ} (N : TrineNodalFaceInverse hAcc x upper b s₀)

/-- `ev_node` of the bundle, at the base point of its disc chart. -/
abbrev nodeEvaluation := trineFaceNodeEvaluation hAcc x s₀ upper N.disc.data.centre

/-- The actual node-matched operator `(D_disc ⊕ D_strip)` on `{ev_disc ξ = ev_node η}`. -/
abbrev matchedOperator :=
  (((fderiv ℝ N.disc.data.residual 0).comp N.disc.data.slice.ker.subtypeL).prodMap
    (trineStationaryChart hAcc x).derivative).domRestrict
    (nodeDifference (fderiv ℝ N.disc.data.evaluation 0) N.nodeEvaluation).ker

/-- **(T2) The nodal operator of a trine face is an isomorphism**: bijective, `N.nodal.inverse` is
its inverse on both sides, and it underlies a continuous linear equivalence with inverse
`N.nodal.inverse`. -/
theorem matched_bijective :
    Bijective N.matchedOperator ∧
      N.matchedOperator.comp N.nodal.inverse =
        ContinuousLinearMap.id ℝ (Lp Fibre₃ discExponent μD × StripLp (E := Fibre₃) 4) ∧
      N.nodal.inverse.comp N.matchedOperator =
        ContinuousLinearMap.id ℝ
          (nodeDifference (fderiv ℝ N.disc.data.evaluation 0) N.nodeEvaluation).ker ∧
      ∃ e : (nodeDifference (fderiv ℝ N.disc.data.evaluation 0) N.nodeEvaluation).ker ≃L[ℝ]
          (Lp Fibre₃ discExponent μD × StripLp (E := Fibre₃) 4),
        (e : (nodeDifference (fderiv ℝ N.disc.data.evaluation 0) N.nodeEvaluation).ker →L[ℝ]
            (Lp Fibre₃ discExponent μD × StripLp (E := Fibre₃) 4)) = N.matchedOperator ∧
          (e.symm : (Lp Fibre₃ discExponent μD × StripLp (E := Fibre₃) 4) →L[ℝ]
            (nodeDifference (fderiv ℝ N.disc.data.evaluation 0) N.nodeEvaluation).ker) =
            N.nodal.inverse :=
  N.nodal.isomorphism_regularChart (trineStationaryChart hAcc x)
    N.disc.data.discEvaluation_injective_ker

/-- The strip inverse of every bundle is the inverse of the strip operator. -/
theorem stripInverse_eq : N.nodal.stripInverse = (trineStationaryChart hAcc x).inverse := by
  refine ContinuousLinearMap.ext fun y ↦ (trineStationaryChart hAcc x).injective_derivative ?_
  have h1 := DFunLike.congr_fun N.nodal.stripInverse_spec y
  have h2 := DFunLike.congr_fun (trineStationaryChart hAcc x).inverse_spec.1 y
  exact h1.trans h2.symm

/-- The base point of the bundle lies over the end of the chord on the side. -/
theorem centre_embedding :
    (trineArcBrane upper).embedding N.disc.data.centre = x.val (sideEndpoint upper) :=
  N.disc.centre_embedding

/-- **(T3) The base point is canonical**: it is THE point of the brane over the chord end, so
`ev_node` depends only on the face and the node. -/
theorem centre_unique {y : (trineArcBrane upper).carrier}
    (hy : (trineArcBrane upper).embedding y = x.val (sideEndpoint upper)) :
    N.nodeEvaluation = trineFaceNodeEvaluation hAcc x s₀ upper y := by
  rw [N.disc.centre_unique hy]

/-- **(T3) The matching condition is the physical node condition.** For a smooth disc variation
`ξ` (weighted jet `v` in the marked slice) and a smooth strip variation `η` (weighted jet `w`),
`ev_disc v = ev_node w` iff the tangent vector `(frame_disc 0 1)⁻¹ (ξ 1)` of the disc variation at
the mark equals the tangent vector `(frame_strip centre node)⁻¹ (η node)` of the strip variation at
the node `(s₀, sideTime upper)` of the chosen chart at its centre. -/
theorem discEvaluation_eq_nodeEvaluation_iff (v : N.disc.data.slice.ker) (ξ : ℂ → Fibre₃)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedDisc)
    (hv : (v.val.val : ℂ → Fibre₃ × Fibre₃ × Fibre₃) =ᵐ[μD]
      surfaceJet compactDiscNorm Floer.closedDisc ξ)
    (w : StripW1p δ (trineStationaryChart hAcc x).chart.planes 4) (η : ℝ × ℝ → Fibre₃)
    (hη : ContDiffOn ℝ ∞ η Floer.closedStrip)
    (hw : (w.val : ℝ × ℝ → Fibre₃ × Fibre₃ × Fibre₃) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ η) :
    fderiv ℝ N.disc.data.evaluation 0 v = N.nodeEvaluation w ↔
      tangentSpaceCastModel I₃ (N.disc.data.map 0 1) ((N.disc.data.frame 0 1).symm (ξ 1)) =
        tangentSpaceCastModel I₃
          (stripMap ((trineStationaryChart hAcc x).chart.map (trineStationaryChart hAcc x).centre)
            (s₀, sideTime upper))
          (((trineStationaryChart hAcc x).chart.frame (trineStationaryChart hAcc x).centre
            (s₀, sideTime upper)).symm (η (s₀, sideTime upper))) := by
  have hinj := trineArcBrane_mfderiv_injective upper N.disc.data.centre
  have hD := N.disc.discEvaluation_reading v ξ hξ hv
  have hy := N.centre_embedding
  cases upper
  · have hy' : (trineArcBrane false).embedding N.disc.data.centre =
        stripMap ((trineStationaryChart hAcc x).chart.map (trineStationaryChart hAcc x).centre)
          (s₀, 0) :=
      hy.trans ((trineStationaryChart hAcc x).stationary_endpoint_lower s₀).symm
    have hS := lowerChartNodeEvaluation_smooth (trineStationaryChart hAcc x).realized
      (trineStationaryChart hAcc x).centre_mem (trineArcBrane_valid_of_acceptance hAcc false) s₀
      hy' η w hη hw
    have e1 : tangentSpaceCastModel I₃ (N.disc.data.map 0 1)
        ((N.disc.data.frame 0 1).symm (ξ 1)) =
        (mfderiv (trineArcBrane false).model I₃ (trineArcBrane false).embedding
          N.disc.data.centre (fderiv ℝ N.disc.data.evaluation 0 v) : Fibre₃) := hD.symm
    have e2 : tangentSpaceCastModel I₃
        (stripMap ((trineStationaryChart hAcc x).chart.map (trineStationaryChart hAcc x).centre)
          (s₀, sideTime false))
        (((trineStationaryChart hAcc x).chart.frame (trineStationaryChart hAcc x).centre
          (s₀, sideTime false)).symm (η (s₀, sideTime false))) =
        (mfderiv (trineArcBrane false).model I₃ (trineArcBrane false).embedding
          N.disc.data.centre (N.nodeEvaluation w) : Fibre₃) := hS.symm
    constructor
    · intro h
      exact e1.trans ((congrArg (mfderiv (trineArcBrane false).model I₃
        (trineArcBrane false).embedding N.disc.data.centre) h).trans e2.symm)
    · intro h
      exact hinj (e1.symm.trans (h.trans e2))
  · have hy' : (trineArcBrane true).embedding N.disc.data.centre =
        stripMap ((trineStationaryChart hAcc x).chart.map (trineStationaryChart hAcc x).centre)
          (s₀, 1) :=
      hy.trans ((trineStationaryChart hAcc x).stationary_endpoint_upper s₀).symm
    have hS := upperChartNodeEvaluation_smooth (trineStationaryChart hAcc x).realized
      (trineStationaryChart hAcc x).centre_mem (trineArcBrane_valid_of_acceptance hAcc true) s₀
      hy' η w hη hw
    have e1 : tangentSpaceCastModel I₃ (N.disc.data.map 0 1)
        ((N.disc.data.frame 0 1).symm (ξ 1)) =
        (mfderiv (trineArcBrane true).model I₃ (trineArcBrane true).embedding
          N.disc.data.centre (fderiv ℝ N.disc.data.evaluation 0 v) : Fibre₃) := hD.symm
    have e2 : tangentSpaceCastModel I₃
        (stripMap ((trineStationaryChart hAcc x).chart.map (trineStationaryChart hAcc x).centre)
          (s₀, sideTime true))
        (((trineStationaryChart hAcc x).chart.frame (trineStationaryChart hAcc x).centre
          (s₀, sideTime true)).symm (η (s₀, sideTime true))) =
        (mfderiv (trineArcBrane true).model I₃ (trineArcBrane true).embedding
          N.disc.data.centre (N.nodeEvaluation w) : Fibre₃) := hS.symm
    constructor
    · intro h
      exact e1.trans ((congrArg (mfderiv (trineArcBrane true).model I₃
        (trineArcBrane true).embedding N.disc.data.centre) h).trans e2.symm)
    · intro h
      exact hinj (e1.symm.trans (h.trans e2))

/-- **(T3) Uniqueness of the node evaluation (lower side)**, for every element of the source. -/
theorem nodeEvaluation_unique_lower {b' : TrineFaceFibre F aL x false}
    (N : TrineNodalFaceInverse hAcc x false b' s₀)
    (L : StripW1p δ (trineStationaryChart hAcc x).chart.planes 4 →L[ℝ]
      (trineArcBrane false).modelSpace)
    (hL : ∀ w, tangentSpaceCast I₃ ((trineArcBrane false).embedding N.disc.data.centre)
        (stripMap ((trineStationaryChart hAcc x).chart.map (trineStationaryChart hAcc x).centre)
          (s₀, 0))
        (mfderiv (trineArcBrane false).model I₃ (trineArcBrane false).embedding N.disc.data.centre
          (L w)) =
      ((trineStationaryChart hAcc x).chart.frame (trineStationaryChart hAcc x).centre
          (s₀, 0)).symm
        (stripPointValue δ (trineStationaryChart hAcc x).chart.planes (s₀, 0)
          (lowerPoint_mem s₀) w)) :
    L = N.nodeEvaluation :=
  (trineStationaryChart hAcc x).lowerNodeEvaluation_unique_spec
    (trineArcBrane_valid_of_acceptance hAcc false) s₀
    (N.centre_embedding.trans ((trineStationaryChart hAcc x).stationary_endpoint_lower s₀).symm) L hL

/-- **(T3) Uniqueness of the node evaluation (upper side)**, for every element of the source. -/
theorem nodeEvaluation_unique_upper {b' : TrineFaceFibre F aL x true}
    (N : TrineNodalFaceInverse hAcc x true b' s₀)
    (L : StripW1p δ (trineStationaryChart hAcc x).chart.planes 4 →L[ℝ]
      (trineArcBrane true).modelSpace)
    (hL : ∀ w, tangentSpaceCast I₃ ((trineArcBrane true).embedding N.disc.data.centre)
        (stripMap ((trineStationaryChart hAcc x).chart.map (trineStationaryChart hAcc x).centre)
          (s₀, 1))
        (mfderiv (trineArcBrane true).model I₃ (trineArcBrane true).embedding N.disc.data.centre
          (L w)) =
      ((trineStationaryChart hAcc x).chart.frame (trineStationaryChart hAcc x).centre
          (s₀, 1)).symm
        (stripPointValue δ (trineStationaryChart hAcc x).chart.planes (s₀, 1)
          (upperPoint_mem s₀) w)) :
    L = N.nodeEvaluation :=
  (trineStationaryChart hAcc x).upperNodeEvaluation_unique_spec
    (trineArcBrane_valid_of_acceptance hAcc true) s₀
    (N.centre_embedding.trans ((trineStationaryChart hAcc x).stationary_endpoint_upper s₀).symm) L hL

end TrineNodalFaceInverse

set_option maxHeartbeats 6400000 in
variable (hAcc) in
/-- **(T4) Fixed charts for `S`.** If the chords of `S` are finite (e.g. `0 < εL < π`,
`finite_trineChords`), one disc chart per face of the complete carrier `TrineFaceCarrier F aL`,
chosen BEFORE the nodes and kept for every node assignment, and for every assignment one constant
bounding the explicit bound `N.nodal.bound` (hence `‖R‖ = inverseNorm`). -/
theorem exists_fixed_charts_common_bound_trine
    [Finite (HamiltonianChord (F.data aL) globalTrine globalEquators)] :
    ∃ chart : ∀ c : TrineFaceCarrier F aL, TrineFaceChart F aL c.2.2,
      ∀ node : TrineFaceCarrier F aL → ℝ,
        ∃ (C : ℝ) (data : ∀ c : TrineFaceCarrier F aL,
            TrineNodalFaceInverse hAcc c.1 c.2.1 c.2.2 (node c)),
          0 ≤ C ∧ ∀ c, (data c).disc = chart c ∧ (data c).nodal.bound ≤ C ∧
            (data c).nodal.inverseNorm ≤ C := by
  have := finite_trineFaceCarrier (F := F) (a := aL)
  let chart : ∀ c : TrineFaceCarrier F aL, TrineFaceChart F aL c.2.2 := fun c ↦
    Classical.choice (nonempty_trineFaceChart F aL c.1 c.2.1 c.2.2)
  refine ⟨chart, fun node ↦ ?_⟩
  have hex : ∀ c : TrineFaceCarrier F aL,
      ∃ N : TrineNodalFaceInverse hAcc c.1 c.2.1 c.2.2 (node c), N.disc = chart c :=
    fun c ↦ TrineFaceChart.exists_trineNodalFaceInverse (hAcc := hAcc) (node c) (chart c)
  choose data hdata using hex
  obtain ⟨M, hM⟩ := (Set.finite_range fun c ↦ (data c).nodal.bound).bddAbove
  refine ⟨max M 0, data, le_max_right M 0, fun c ↦ ⟨hdata c, ?_, ?_⟩⟩
  · exact (hM ⟨c, rfl⟩).trans (le_max_left M 0)
  · exact ((data c).nodal.inverseNorm_le_bound).trans ((hM ⟨c, rfl⟩).trans (le_max_left M 0))

variable (hAcc) in
/-- **(T4)** The same at every scale `0 < εL < π` (finite chords: `finite_trineChords`). -/
theorem exists_fixed_charts_common_bound_trine_of_scale (hε : 0 < εL) (hπ : εL < Real.pi) :
    ∃ chart : ∀ c : TrineFaceCarrier F aL, TrineFaceChart F aL c.2.2,
      ∀ node : TrineFaceCarrier F aL → ℝ,
        ∃ (C : ℝ) (data : ∀ c : TrineFaceCarrier F aL,
            TrineNodalFaceInverse hAcc c.1 c.2.1 c.2.2 (node c)),
          0 ≤ C ∧ ∀ c, (data c).disc = chart c ∧ (data c).nodal.bound ≤ C ∧
            (data c).nodal.inverseNorm ≤ C := by
  have := finite_trineChords (F := F) (a := aL) hε hπ
  exact exists_fixed_charts_common_bound_trine hAcc

end JainFirst.Unconditional.DiscRightInverse
