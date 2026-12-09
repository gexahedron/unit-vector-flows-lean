module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialFeatureTail
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.Native.BlockF2TraceBound

/-! The physical graph features and their full first derivatives converge
in the growing central overlap. The transverse time slot stays exact. -/

public noncomputable section

open Filter Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

variable {V E W : Type} [Fintype V] [Fintype E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "Spheres" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Point" => (ℝ × ℝ)
local notation "S" => Floer.closedStrip
local notation "Width" => Icc (0 : ℝ) 1
local notation "side" b => (ite (b = true) chordFinish chordStart)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "v" => heightGraphStripStraightenedMap G X Y φ u
local notation "feature" => roundGraphSpatialFeatureMap G φ u T
local notation "Features" => RoundGraphSpatialFeature E

/-- The only nonzero derivative of the limiting feature map is the exact
coordinate `t` in the first slot. -/
@[expose] def roundGraphIdealFeatureDerivative (E : Type) [Fintype E] : Point →L[ℝ] RoundGraphSpatialFeature E :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0

/-- The full coordinate jet has the genuine common end profile. -/
theorem exists_roundGraphSpatialFeature_tail_jet_of_chart
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate v d) (T.coords d).matrix)
    (positive : Bool) {a : Spheres} (ha : ∀ t, v (side positive,t) = a)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ,W) Spheres W ∞) (hψ : a ∈ ψ.source) (hψ₀ : ψ a = 0)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail positive) (𝓝 0))
    (hρ₀ : ∀ᶠ s in tail positive, 0 ≤ ρ s) {C : ℝ} (hC : 0 < C)
    (hProfile : ∀ᶠ s in tail positive, ∀ t ∈ Width,
      stripMap v (s,t) ∈ ψ.source ∧
      ‖ψ (stripMap v (s,t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap v) S (s,t)‖ ≤ C*ρ s) :
    (∀ t, T.matrixMap (side positive,t) = T.matrixMap (side positive,stripTransportMidpoint)) ∧
    ∃ B > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t : ChordInterval,
      ‖feature (s,(t : ℝ))-roundGraphSpatialFeatures G φ u T (side positive,t)‖ +
      ‖fderivWithin ℝ feature S (s,(t : ℝ))-roundGraphIdealFeatureDerivative E‖ ≤ B*ρ s := by
  let R (z : Point) := fun d : D ↦ ofLp (stripMap v z d : Vec3)
  let J := stripMap T.matrixMap
  have hu := heightGraphStripStraightenedMap_smooth G X Y φ u
  obtain ⟨hEnd,B,hB,hBounds⟩ := T.exists_certified_end_C1_of_chart hCert hu
    positive ha ψ hψ hψ₀ hρ hρ₀ hC hProfile
  have hR : ContDiffOn ℝ ∞ R S := by
    apply contDiffOn_pi.2
    intro d
    have hd : ContMDiff Iₛ (𝓡 2) ∞ (fun q : Spheres ↦ q d) := contMDiff_apply (i := d)
    exact ((contMDiff_unitSphere_raw.comp hd).comp_contMDiffOn hu).contDiffOn
  have hJ : ContDiffOn ℝ ∞ J S := T.matrixMap_smooth
  have hEq : EqOn feature (fun z : Point ↦ (z.2,R z,J z)) S := by
    intro z hz
    apply Prod.ext
    · exact roundGraphSpatialFeatureMap_time G φ u T hz
    · rfl
  refine ⟨hEnd,B,hB,?_⟩
  filter_upwards [hBounds] with s hs t
  let z : Point := (s,(t : ℝ))
  let A := fderivWithin ℝ R S z
  let B' := fderivWithin ℝ J S z
  have hz : z ∈ S := t.property
  have hD : fderivWithin ℝ feature S z = (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (A.prod B') := by
    rw [fderivWithin_congr' hEq hz]
    exact (hasFDerivAt_snd.hasFDerivWithinAt.prodMk
      (((hR.differentiableOn (by simp)) z hz).hasFDerivWithinAt.prodMk
        ((hJ.differentiableOn (by simp)) z hz).hasFDerivWithinAt)).fderivWithin
        (uniqueDiffOn_closedStrip z hz)
  have hIdeal : fderivWithin ℝ feature S z-roundGraphIdealFeatureDerivative E =
      (0 : Point →L[ℝ] ℝ).prod (A.prod B') := by
    rw [hD,roundGraphIdealFeatureDerivative]
    ext x <;> simp
  have hValue : feature z-roundGraphSpatialFeatures G φ u T (side positive,t) =
      (0,R z-(fun d ↦ ofLp (a d : Vec3)),J z-T.matrixMap (side positive,stripTransportMidpoint)) := by
    rw [hEq hz]
    change ((t : ℝ),R z,J z)-(t.val,(fun d ↦ ofLp (v (side positive,t) d : Vec3)),
      T.matrixMap (side positive,t)) = _
    rw [ha t,hEnd t,Prod.mk_sub_mk,sub_self]
    rfl
  have hV : ‖feature z-roundGraphSpatialFeatures G φ u T (side positive,t)‖ ≤
      ‖R z-(fun d ↦ ofLp (a d : Vec3))‖+‖J z-T.matrixMap (side positive,stripTransportMidpoint)‖ := by
    rw [hValue,Prod.norm_def,Prod.norm_def,norm_zero,max_eq_right (by positivity)]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hU : ‖fderivWithin ℝ feature S z-roundGraphIdealFeatureDerivative E‖ ≤ ‖A‖+‖B'‖ := by
    rw [hIdeal,ContinuousLinearMap.opNorm_prod,Prod.norm_def,norm_zero,
      max_eq_right (by positivity),ContinuousLinearMap.opNorm_prod,Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hBz := hs t t.property
  change ‖R z-(fun d ↦ ofLp (a d : Vec3))‖+‖A‖+
    ‖J z-T.matrixMap (side positive,stripTransportMidpoint)‖+‖B'‖ ≤ B*ρ s at hBz
  exact (add_le_add hV hU).trans (by linarith only [hBz])

end JainFirst.Floer.V4
