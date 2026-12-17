module

public import JainFirst.Floer.RoundTrineDiscMarkedModel
public import JainFirst.Floer.RoundTrineDiscClosedMapJets
public import JainFirst.Floer.RoundTrineDiscIntrinsicContact
public import JainFirst.Floer.MinimalDiscTrineWeakCoverage
import all JainFirst.Floer.MinimalDiscTrineWeakCoverage
import all JainFirst.PaperFaithful.Pearl2.DiscParametricPhysicalEquation
public import JainFirst.Native.TrineDiscEvaluationHomeomorph
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import all JainFirst.Native.TrineDiscEvaluationHomeomorph
import all JainFirst.Floer.Disc
import all JainFirst.Floer.Triangle
import all JainFirst.J0TriangleRotations
import all JainFirst.TrineRotatedDiscs
import all JainFirst.DiscLinearizationTrine

/-!
# Actual selected round marked representatives enter the normalized graph

Use the verified continuous marked section of the real native evaluation
homeomorphism. Its actual closed-source maps converge in all affine jets
and hence in the complete weak graph. The intrinsic complementary contact
is exactly the analytic slice. This furnishes actual native representatives
inside any sufficiently small chart of normalized weak zeros.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev JainFirst.NativeInterface.V2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 3650000

local notation "V" => TrineComplexCoordinates
local notation "K" => closedBall (0 : ℂ) 1

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

/-- The actual target value of the marked round reference after the physical rotation. -/
def roundTrineReferenceEvaluation (i : Fin 3) (g : TriangleRotationGroup) : triangle :=
  (triangleRotatedReference i g).map.val.eval ((triangleRotatedReference i g).mark 0)

theorem triangleClassMarkedSection_roundTrineReference (i : Fin 3) (g : TriangleRotationGroup) :
    triangleClassMarkedSection i (roundTrineReferenceEvaluation i g) = triangleRotatedReference i g := by
  let p := roundTrineReferenceEvaluation i g
  have hp : triangleProjectiveRotationPoint g (trineReferencePoint i) = p := by rfl
  have he : trineEvaluationRotation i p = g := by
    apply (triangleProjectiveRotationPoint_bijective (trineReferencePoint i)).1
    exact (trineEvaluationRotation_point i p).trans hp.symm
  change triangleRotatedReference i (trineEvaluationRotation i p) = triangleRotatedReference i g
  rw [he]

private theorem roundRotatedReference_intrinsicDiagonal_zero (i : Fin 3) (g : TriangleRotationGroup) :
    let p := (triangleRotatedReference i g).map.val 0
    (trineDiagonalProjection i p).1 = (trineDiagonalProjection i p).2 := by
  let r := rotatedTrineDisc i 0
  have hr : triangleProjectiveRotation g (riemannTrineToRound r) = riemannTrineToRound (g.val • r) := by
    apply riemannTrineToRound.symm.injective
    have H := triangleProjectiveRotation_coordinates g (riemannTrineToRound r)
    simpa only [triangleCoordinates_apply, Homeomorph.symm_apply_apply] using H
  dsimp only
  rw [triangleRotatedReference_apply, hr]
  dsimp only [r]
  fin_cases i <;>
    simp [rotatedTrineDisc, JainFirst.rotateTriple, Function.iterate_succ_apply',
      trineDisc, riemannTrineToRound, trineDiagonalProjection]

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- Every actual nearby evaluation point has its true normalized representative
inside the given local graph chart of the analytically marked slice. -/
theorem eventually_roundTrineNativeMarkedSection_inGraph (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (e : RoundTrineDiscBoundaryChart hq i)
    (he₀ : 0 ∈ e.source) (he : e 0 = triangleBoundaryDisc hq i)
    (heFlat : ∀ ξ ∈ e.source, roundTrineDiscFlattenedGraph hq i (e ξ).val = ξ.val)
    (hzero : triangleDiscNonlinearDbar hq i e 0 = 0)
    (U : Set (RoundTrineDiscMarkedWeakZero hq i e)) (hU : IsOpen U)
    (hU₀ : (⟨0, hzero⟩ : RoundTrineDiscMarkedWeakZero hq i e) ∈ U) :
    ∀ᶠ p in 𝓝 (roundTrineReferenceEvaluation i g),
      MapsTo (triangleClassMarkedSection i p).map.val closedDisc (trineRotatedAffineChart i g).source ∧
      ∃ ξ ∈ U, ξ.val.val ∈ e.source ∧
      ∀ z : K, representativeL hq (e ξ.val.val).val z =
        trineRotatedAffineChart i g ((triangleClassMarkedSection i p).map.val z) := by
  let ψ := trineRotatedAffineChart i g
  let p₀ := roundTrineReferenceEvaluation i g
  let good (p : triangle) := MapsTo (triangleClassMarkedSection i p).map.val closedDisc ψ.source ∧
    ∃ ξ ∈ U, ξ.val.val ∈ e.source ∧
    ∀ z : K, representativeL hq (e ξ.val.val).val z = ψ ((triangleClassMarkedSection i p).map.val z)
  change ∀ᶠ p in 𝓝 p₀, good p
  by_contra hb
  obtain ⟨p, hp, hn⟩ := Filter.exists_seq_forall_of_frequently (not_eventually.1 hb)
  let u (n : ℕ) := (triangleClassMarkedSection i (p n)).map
  let v := (triangleRotatedReference i g).map
  have hc : Continuous (fun p : triangle ↦ (triangleClassMarkedSection i p).map.val.closedMap) := by
    have h := (continuous_induced_dom (f := fun u : MarkedDisc (L := triangle)
      triangleProductStructure 1 (trineDiagonalBasis i) ↦ (u.map.val.closedMap, u.mark.toFun))).fst
    exact h.comp (continuous_triangleClassMarkedSection i)
  have hc₀ : Tendsto (fun n ↦ (u n).val.closedMap) atTop (𝓝 v.val.closedMap) := by
    have h := (hc.tendsto p₀).comp hp
    rwa [show triangleClassMarkedSection i p₀ = triangleRotatedReference i g from
      triangleClassMarkedSection_roundTrineReference i g] at h
  have hv : MapsTo v.val closedDisc ψ.source := by
    intro z _
    rw [show v.val z = _ from triangleRotatedReference_apply i g z]
    exact rotatedModel_mem_trineRotatedAffineChart i g z
  have hmodel : ψ ∘ v.val = triangleDiscCoordinates i := by
    funext z
    exact (congrArg ψ (triangleRotatedReference_apply i g z)).trans (trineRotatedAffineChart_rotatedModel i g z)
  obtain ⟨hψ, hJets⟩ := tendsto_roundTrineAffineJets_of_closedMap i g u v hc₀ hv
  rw [hmodel] at hJets
  let J := fun _ : ℝ ↦ triangleProductStructure
  let A := discStructureCorrection (trineDiscStructureInChart J i g)
  have hA : ∀ (t : ℝ) (x : V), A (t, x) = 0 := by
    intro t x
    unfold A discStructureCorrection trineDiscStructureInChart J
    rw [trineRotatedAffineChart_productCoefficient, sub_self, ContinuousLinearMap.zero_comp]
  have hC : Continuous A := by
    have h : A = (fun _ : ℝ × V ↦ 0) := funext fun p ↦ hA p.1 p.2
    exact h.symm ▸ continuous_const
  obtain ⟨x, hx, hxrep⟩ := exists_strongTrineCoordinates_of_rotatedAffineJets hq i g J
    (fun _ ↦ (0 : ℝ)) u hψ hJets hC
  let η (n : ℕ) := e.symm (x n)
  have htarget : triangleBoundaryDisc hq i ∈ e.target := he ▸ e.map_source he₀
  have hη : Tendsto η atTop (𝓝 0) := by
    have h := (e.continuousAt_symm htarget).tendsto.comp hx
    rwa [show e.symm (triangleBoundaryDisc hq i) = 0 from he ▸ e.left_inv he₀] at h
  have hx_tgt := hx.eventually (e.open_target.mem_nhds htarget)
  have hgood : ∀ᶠ n in atTop, ∃ ξ : RoundTrineDiscMarkedWeakZero hq i e,
      ξ.val.val = η n ∧ η n ∈ e.source ∧
      ∀ z : K, representativeL hq (e ξ.val.val).val z = ψ ((u n).val z) := by
    filter_upwards [hψ, hxrep, hx_tgt] with n hnψ hn_rep hnT
    have hSrc : η n ∈ e.source := e.map_target hnT
    have hEq : e (η n) = x n := e.right_inv hnT
    have hC₀ : markedCentreContact i (ψ ((u n).val 0)) = 0 := by
      have hB := roundRotatedReference_intrinsicDiagonal_zero i (trineEvaluationRotation i (p n))
      exact (roundTrineMarkedCentreContact_iff_intrinsicDiagonal i g _ (hnψ (by simp))).2 hB
    have hs : η n ∈ (roundTrineDiscMarkedSlice hq i).ker := by
      apply (roundTrineDiscMarkedSlice_mem_ker_iff_actualContact hq i (heFlat (η n) hSrc)).2
      rw [hEq, hn_rep.1]
      exact hC₀
    have hf : triangleDiscNonlinearDbar hq i e (η n) = 0 := by
      change dbarL (e (η n)).val = 0
      rw [hEq]
      have h := hn_rep.2
      rwa [parametricDiscDbar_zero hq A hC (hA 0)] at h
    exact ⟨⟨⟨η n, hs⟩, hf⟩, rfl, hSrc, fun z ↦ by rw [hEq]; exact hn_rep.1 z⟩
  classical
  let ξ₀ : RoundTrineDiscMarkedWeakZero hq i e := ⟨0, hzero⟩
  let P (n : ℕ) (y : RoundTrineDiscMarkedWeakZero hq i e) : Prop :=
    y.val.val = η n ∧ η n ∈ e.source ∧
      ∀ z : K, representativeL hq (e y.val.val).val z = ψ ((u n).val z)
  let y (n : ℕ) := if h : ∃ ξ, P n ξ then h.choose else ξ₀
  have hy : ∀ᶠ n in atTop, P n (y n) := by
    filter_upwards [hgood] with n hn'
    have h : ∃ ξ, P n ξ := hn'
    simpa only [y, dite_eq_left h] using h.choose_spec
  have hy₀ : Tendsto y atTop (𝓝 ξ₀) := by
    rw [tendsto_subtype_rng, tendsto_subtype_rng]
    exact hη.congr' (hy.mono fun _ h ↦ h.1.symm)
  obtain ⟨n, hny, hnψ⟩ := (((hy₀.eventually (hU.mem_nhds hU₀)).and hy).and hψ).exists
  exact hn n ⟨hnψ, y n, hny.1, hny.2.1.symm ▸ hny.2.2.1, hny.2.2.2⟩

end JainFirst.PaperFaithful.Pearl2
