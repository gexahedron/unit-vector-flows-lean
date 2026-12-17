module

public import JainFirst.Pairwise.TrineSpatialSectionEndChart
public import JainFirst.Floer.V4.PairExistence.StripProductTransportTailC1
public import JainFirst.Floer.V4.PairExistence.StripJetFeatureBackground
import all JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Pairwise.TrineProductReindex

/-!
# The true bounded trine spatial first jet

The original strip positions and its certified rotation transport have
genuine first-jet decay on the two constant-chord ends. Together with
compactness of the middle this bounds the chart's exact background; time
retains its own literal derivative, and is not frozen on the ends.
-/

public noncomputable section

open Filter Function Manifold Matrix Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 TrineReindex
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 160000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "S" => Floer.closedStrip
local notation "P" => (Fin 3 → UnitSphere)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "side" b => (ite (b = true) chordFinish chordStart)

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
local notation "K" => trineSpatialIndexedMap u.map
local notation "feature" => trineSpatialResidualFeatureMap u.map T

/-- Uniform first-jet decay of the actual physical and rotation fields on
one end of the original-frame chart, with the exact whole end matrix. -/
theorem exists_trineSpatialFeature_end_C1
    (hCert : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate K i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (out : Bool) {a : TrineProduct} (ha : ∀ t, (if out then output else input).val t = a) :
    let R : Point → Fin 3 → Fin 3 → ℝ := fun w i ↦ ofLp (stripMap K w i : Vec3)
    let M := stripMap T.matrixMap
    let m := T.matrixMap (side (!out), stripTransportMidpoint)
    (∀ t, T.matrixMap (side (!out), t) = m) ∧
    ∃ B > (0 : ℝ), ∀ᶠ s in tail (!out), ∀ t ∈ Width,
      ‖R (s, t) - (fun i ↦ ofLp (toPi a i : Vec3))‖ + ‖fderivWithin ℝ R S (s, t)‖ +
      ‖M (s, t) - m‖ + ‖fderivWithin ℝ M S (s, t)‖ ≤ B * Real.exp (-γ * |s|) := by
  obtain ⟨ψ, hψ, h0, C, hC, hprof⟩ := exists_trineSpatialCenteredEndProfile u hDecay out ha
  let R : Point → Fin 3 → Fin 3 → ℝ := fun w i ↦ ofLp (stripMap K w i : Vec3)
  let ρ (s : ℝ) := Real.exp (-γ * |s|)
  have ht : (if out then (atBot : Filter ℝ) else atTop) = tail (!out) := by cases out <;> rfl
  rw [ht] at hprof
  have habs : Tendsto (fun s : ℝ ↦ |s|) (tail (!out)) atTop := by
    cases out
    · exact tendsto_abs_atTop_atTop
    · exact tendsto_abs_atBot_atTop
  have hρ : Tendsto ρ (tail (!out)) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))
  have hρ₀ : ∀ᶠ s in tail (!out), 0 ≤ ρ s := Eventually.of_forall fun _ ↦ Real.exp_nonneg _
  have hend (t : ChordInterval) : K (side (!out), t) = toPi a := by
    rw [trineSpatialIndexedMap_apply]
    apply congrArg toPi
    cases out
    · exact (u.atInput t).trans (ha t)
    · exact (u.atOutput t).trans (ha t)
  have hRaw (i : Fin 3) : ∃ C > (0 : ℝ), ∀ᶠ s in tail (!out), ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (fun w ↦ R w i) S (s, t) ∧
      ‖R (s, t) i - ofLp (toPi a i : Vec3)‖ +
        ‖fderivWithin ℝ (fun w ↦ R w i) S (s, t)‖ ≤ C * ρ s := by
    let raw (x : TrineProduct) := ofLp (toPi x i : Vec3)
    have hraw : ContMDiff I₃ 𝓘(ℝ, Fin 3 → ℝ) ∞ raw :=
      contMDiff_unitSphere_raw.comp ((contMDiff_apply (i := i)).comp contMDiff_toPi)
    exact exists_closedStrip_tail_C1_smoothReadout ψ hψ h0 raw hraw u.smooth hρ hC hprof
  obtain ⟨hm, B, hB, hmat⟩ := T.exists_certified_end_C1 hCert (!out) hend hρ hρ₀ hRaw
  obtain ⟨A, hA, hraw⟩ := exists_closedStrip_tail_C1_pi R
    (fun i ↦ ofLp (toPi a i : Vec3)) hρ₀ hRaw
  refine ⟨hm, A + B, add_pos hA hB, ?_⟩
  filter_upwards [hraw, hmat] with s hs hms
  intro t ht
  change _ ≤ (A + B) * ρ s
  rw [add_mul]
  linarith only [(hs t ht).2, hms t ht]

/-- The actual finite background has no unproved first-derivative
boundedness premise: compactification, native end decay, and the certified
spatial transport provide it. -/
theorem exists_trineSpatialJetBackground
    (hCert : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate K i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (a : Bool → TrineProduct) (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out) :
    ∃ b : Point →ᵇ TrineSpatialJetFeatures,
      (∀ w ∈ S, b w = trineSpatialResidualJetAt u.map T w) ∧
      closure (range b) ⊆ Prod.fst ⁻¹' range (trineSpatialFeatures u.map T) := by
  let R : Point → Fin 3 → Fin 3 → ℝ := fun w i ↦ ofLp (stripMap K w i : Vec3)
  let M := stripMap T.matrixMap
  have hR : ContDiffOn ℝ ∞ R S := by
    apply contDiffOn_pi.2
    intro i
    have hi : ContMDiff Iπ (𝓡 2) ∞ (fun q : P ↦ q i) := contMDiff_apply (i := i)
    exact ((contMDiff_unitSphere_raw.comp (hi.comp contMDiff_toPi)).comp_contMDiffOn u.smooth).contDiffOn
  have hM : ContDiffOn ℝ ∞ M S := T.matrixMap_smooth
  have hEq : EqOn feature (fun z : Point ↦ (z.2, R z, M z)) S := by
    intro z hz
    exact Prod.ext (trineSpatialResidualFeatureMap_time u.map T hz) rfl
  have hDf (z : Point) (hz : z ∈ S) :
      fderivWithin ℝ feature S z =
        (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          ((fderivWithin ℝ R S z).prod (fderivWithin ℝ M S z)) := by
    rw [fderivWithin_congr' hEq hz]
    exact (hasFDerivAt_snd.hasFDerivWithinAt.prodMk
      (((hR.differentiableOn (by simp)) z hz).hasFDerivWithinAt.prodMk
        ((hM.differentiableOn (by simp)) z hz).hasFDerivWithinAt)).fderivWithin
          (uniqueDiffOn_closedStrip z hz)
  have hb (out : Bool) : ∃ B : ℝ, ∀ᶠ s in tail (!out), ∀ t ∈ Width,
      ‖fderivWithin ℝ feature S (s, t)‖ ≤ B := by
    obtain ⟨_, B, hB, h⟩ := exists_trineSpatialFeature_end_C1 u T hCert hγ hDecay out (ha out)
    refine ⟨max 1 B, ?_⟩
    filter_upwards [h] with s hs
    intro t ht
    let z : Point := (s, t)
    have hh := hs t ht
    have hρ : Real.exp (-γ * |s|) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (abs_nonneg _))
    have h' := hh.trans (mul_le_of_le_one_right hB.le hρ)
    have hA : ‖fderivWithin ℝ R S z‖ ≤ B := by
      change ‖R z - (fun i ↦ ofLp (toPi (a out) i : Vec3))‖ + ‖fderivWithin ℝ R S z‖ +
        ‖M z - T.matrixMap (side (!out), stripTransportMidpoint)‖ + ‖fderivWithin ℝ M S z‖ ≤ B at h'
      linarith only [h', norm_nonneg (R z - (fun i ↦ ofLp (toPi (a out) i : Vec3))),
        norm_nonneg (M z - T.matrixMap (side (!out), stripTransportMidpoint)), norm_nonneg (fderivWithin ℝ M S z)]
    have hB' : ‖fderivWithin ℝ M S z‖ ≤ B := by
      change ‖R z - (fun i ↦ ofLp (toPi (a out) i : Vec3))‖ + ‖fderivWithin ℝ R S z‖ +
        ‖M z - T.matrixMap (side (!out), stripTransportMidpoint)‖ + ‖fderivWithin ℝ M S z‖ ≤ B at h'
      linarith only [h', norm_nonneg (R z - (fun i ↦ ofLp (toPi (a out) i : Vec3))),
        norm_nonneg (M z - T.matrixMap (side (!out), stripTransportMidpoint)), norm_nonneg (fderivWithin ℝ R S z)]
    rw [hDf z ht, ContinuousLinearMap.opNorm_prod, Prod.norm_def,
      ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    exact max_le_max (ContinuousLinearMap.norm_snd_le ..) (max_le hA hB')
  obtain ⟨B, _, hB⟩ := exists_closedStrip_fderivWithin_bound_of_tails
    ((contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth).of_le (by simp)) (hb true) (hb false)
  exact exists_stripJetFeatureBackground (trineSpatialFeatures u.map T)
    ((contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth).of_le (by simp)) hB

end JainFirst.Pairwise.TrineAmbient
