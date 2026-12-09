module

public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsFeatures
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesBackground
public import JainFirst.Floer.V4.PairExistence.StripProductTransportTailC1
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.StripDomain

/-!
# Actual bounds for fixed continuation raw/transport jets

The continuation component is not translated in a compact breaking exterior.
Its required full feature bound follows from the existing ambient first-jet
bound, the actual chord-flow straightening, and the certified finite rotation
transports. This produces the bound for the literal fixed feature map; no
continuity or derivative bound of a moving section is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "S₀" => Floer.closedStrip
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

variable {D : Type} [Fintype D]
local notation "Raw" => D → Fin 3 → ℝ
local notation "Rot" => D → M₃

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {γ : C(ChordInterval, D → UnitSphere)} (C : ChordFlowCoordinates P L₀ L₁ γ V)

/-- The actual raw straightening and the original certified transports
have one common global derivative bound on the physical closed strip. -/
theorem exists_straightTransportFeatures_derivative_bound
    (F : ChordRotationFlow C) (m : C(Square, D → UnitSphere))
    (hm : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap m) S₀)
    (hAmbient : ∃ B, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
        (stripMap m z)) S₀ z‖ ≤ B)
    (T : StripProductTransport (C.straightC m))
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate (C.straightC m) d)
      (T.coords d).matrix) :
    ∃ B, 0 ≤ B ∧ ∀ z ∈ S₀,
      ‖fderivWithin ℝ (stripMap (straightTransportFeatures C m T)) S₀ z‖ ≤ B := by
  obtain ⟨B, hB⟩ := hAmbient
  obtain ⟨Bs, hBs⟩ := F.exists_straight_bound m hm hB
  let Br := rawProjBound D * max Bs 0
  have hBr : 0 ≤ Br := mul_nonneg (rawProjBound_nonneg D) (le_max_right _ _)
  have hRaw (d : D) (z : Point) (hz : z ∈ S₀) :
      ‖fderivWithin ℝ (fun z ↦ rawPt (stripMap (stripSphereCoordinate (C.straightC m) d) z))
        S₀ z‖ ≤ Br :=
    (norm_fderivWithin_straight_raw_le C m hm d hz).trans
      (mul_le_mul (norm_rawProj_le d) ((hBs z hz).trans (le_max_left _ _))
        (norm_nonneg _) (rawProjBound_nonneg D))
  have hTransport (d : D) : ∃ B, 0 ≤ B ∧ ∀ z ∈ S₀,
      ‖fderivWithin ℝ (stripMap (T.coords d).matrix) S₀ z‖ ≤ B :=
    (hCert d).exists_globalFirstJetBound (B := Br)
      (raw_straightC_coordinate_smooth C m hm d) (T.coords d).smooth hBr (hRaw d)
  choose Bt hBt₀ hBt using hTransport
  let Bm := ∑ d, Bt d
  have hBm : 0 ≤ Bm := Finset.sum_nonneg fun d _ ↦ hBt₀ d
  refine ⟨max Br Bm, le_max_of_le_left hBr, fun z hz ↦ ?_⟩
  let f : Point → Raw := fun z d ↦ ofLp (stripMap (C.straightC m) z d : Vec3)
  have hfs : ContDiffOn ℝ ∞ f S₀ :=
    contDiffOn_pi.2 fun d ↦ raw_straightC_coordinate_smooth C m hm d
  have hfd : ‖fderivWithin ℝ f S₀ z‖ ≤ Br :=
    norm_fderivWithin_pi_le'
      (fun d ↦ (raw_straightC_coordinate_smooth C m hm d).differentiableOn (by simp) z hz)
      hz hBr (fun d ↦ hRaw d z hz)
  have htd : ‖fderivWithin ℝ (stripMap T.matrixMap) S₀ z‖ ≤ Bm := by
    apply norm_fderivWithin_pi_le'
      (fun d ↦ (T.coords d).smooth.differentiableOn (by simp) z hz) hz hBm
    intro d
    exact (hBt d z hz).trans
      (Finset.single_le_sum (fun i _ ↦ hBt₀ i) (Finset.mem_univ d))
  have hts : ContDiffOn ℝ ∞ (stripMap T.matrixMap) S₀ := T.matrixMap_smooth
  have hD := ((hfs.differentiableOn (by simp) z hz).hasFDerivWithinAt.prodMk
    (hts.differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_closedStrip_sections z hz)
  change ‖fderivWithin ℝ (fun z ↦ (f z, stripMap T.matrixMap z)) S₀ z‖ ≤ _
  rw [hD, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  exact max_le_max hfd htd

/-- The full value-and-derivative jet of the fixed continuation feature
map is bounded. Compactness supplies the value bound; the preceding actual
transport theorem supplies the physical derivative bound. -/
theorem exists_straightTransportFeatures_jet_bound
    (F : ChordRotationFlow C) (m : C(Square, D → UnitSphere))
    (hm : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap m) S₀)
    (hAmbient : ∃ B, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
        (stripMap m z)) S₀ z‖ ≤ B)
    (T : StripProductTransport (C.straightC m))
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate (C.straightC m) d)
      (T.coords d).matrix) :
    ∃ B, ∀ z ∈ S₀, ‖featureJet (straightTransportFeatures C m T) z‖ ≤ B := by
  obtain ⟨Bd, -, hBd⟩ := exists_straightTransportFeatures_derivative_bound C F m hm hAmbient T hCert
  obtain ⟨Bv, hBv⟩ := (isCompact_range (straightTransportFeatures C m T).continuous)
    .exists_bound_of_continuousOn (f := id) continuousOn_id
  refine ⟨max Bv Bd, fun z hz ↦ norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · exact (hBv _ (mem_range_self (stripParameter z.1, chordParameter z.2))).trans
      (le_max_left _ _)
  · exact (hBd z hz).trans (le_max_right _ _)

end JainFirst.Unconditional.ContinuationEquationContinuity
