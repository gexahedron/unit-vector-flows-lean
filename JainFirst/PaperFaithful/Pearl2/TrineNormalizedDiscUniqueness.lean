module

public import JainFirst.PaperFaithful.Pearl2.TrineSmoothAffineWeakEquation
public import JainFirst.PaperFaithful.Pearl2.TrinePinnedWeakBranch
import all JainFirst.DiscLinearizationTrine
import all JainFirst.PaperFaithful.Pearl2.TrinePinnedWeakBranch

/-! Two sequences of genuinely pinned physical discs converging to the
same axial map agree on their whole closed source on a common tail. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2.Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

local notation "V" => TrineComplexCoordinates
local notation "K" => closedBall (0 : ℂ) 1

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

private theorem triangleDiscSobolev_derivativeL_ae (i : Fin 3) :
    derivativeL (triangleDiscSobolev (p := q) i) =ᵐ[discMeasure]
      fderivWithin ℝ (triangleDiscCoordinates i) closedDisc := by
  have h := (exists_of_contDiff (p := (q : ℝ≥0∞)) (contDiff_triangleDiscCoordinates i)).choose_spec.2
  filter_upwards [h, ae_restrict_mem disc.isOpen.measurableSet] with z hz hzd
  have hnear : closedDisc ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hzd) ball_subset_closedBall
  exact hz.trans (fderivWithin_of_mem_nhds hnear).symm

private theorem sobolev_of_affineJetSequence (i : Fin 3)
    (J : T → SmoothAlmostComplexStructure triangleModel TrineProduct) (s : ℕ → T)
    (u : (n : ℕ) → HolomorphicDisc triangleModel triangle (J (s n)))
    (hU : ∀ᶠ n in atTop, MapsTo (u n).val closedDisc (axialAffineChart i).source)
    (hj : ∀ k : ℕ, TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (axialAffineChart i ∘ (u n).val) closedDisc)
      (iteratedFDerivWithin ℝ k (triangleDiscCoordinates i) closedDisc) atTop closedDisc)
    (Jc : T × V → V →L[ℝ] V)
    (hJc : ∀ t x, Jc (t, x) = (J t).chartPushforward (axialAffineChart i).toOpenPartialHomeomorph x)
    (hC : Continuous (discStructureCorrection Jc)) (a : T → TrineSplitPlane)
    (hp : ∀ᶠ n in atTop,
      markedBoundaryReadout i (axialAffineChart i ((u n).val 1) - triangleDiscCoordinates i 1) = a (s n) ∧
      markedCentreContact i (axialAffineChart i ((u n).val 0)) = 0) :
    ∃ x : ℕ → boundaryMapSet hq (triangleChartLagrangian i),
      Tendsto x atTop (𝓝 (triangleBoundaryDisc hq i)) ∧ ∀ᶠ n in atTop,
        TrinePinnedWeakEquation hq i (discStructureCorrection Jc) hC (a (s n)) (s n) (x n) ∧
        ∀ z : K, representativeL hq (x n).val z = axialAffineChart i ((u n).val z) := by
  let P (n : ℕ) (x : boundaryMapSet hq (triangleChartLagrangian i)) : Prop :=
    (valueL x.val =ᵐ[discMeasure] (axialAffineChart i ∘ (u n).val)) ∧
      (derivativeL x.val =ᵐ[discMeasure] fderivWithin ℝ (axialAffineChart i ∘ (u n).val) closedDisc) ∧
      TrinePinnedWeakEquation hq i (discStructureCorrection Jc) hC (a (s n)) (s n) x ∧
      ∀ z : K, representativeL hq x.val z = axialAffineChart i ((u n).val z)
  have hx : ∀ᶠ n in atTop, ∃ x, P n x := by
    filter_upwards [hU, hp] with n hn hpin
    obtain ⟨x, hv, hd, hrep, hz⟩ := exists_weakAffineDisc_of_holomorphicDisc hq i J (s n) (u n) hn
      Jc (hJc (s n)) hC
    refine ⟨x, hv, hd, ⟨hz, ?_, ?_⟩, hrep⟩
    · rw [hrep (circleInclusion 1)]
      exact hpin.1
    · rw [hrep (⟨0, by simp⟩ : K)]
      exact hpin.2
  classical
  let x (n : ℕ) : boundaryMapSet hq (triangleChartLagrangian i) :=
    if h : ∃ x, P n x then h.choose else triangleBoundaryDisc hq i
  have hxP : ∀ᶠ n in atTop, P n (x n) := by
    filter_upwards [hx] with n hn
    simpa only [x, dite_eq_left hn] using hn.choose_spec
  refine ⟨x, ?_, hxP.mono (fun _ h ↦ h.2.2)⟩
  rw [tendsto_subtype_rng]
  exact tendsto_discW1p_of_uniformClosedJets ENNReal.coe_ne_top
    (hxP.mono fun _ h ↦ ⟨h.1, h.2.1⟩)
    ⟨valueL_triangleDiscSobolev i, triangleDiscSobolev_derivativeL_ae i⟩ hj

include hq in
/-- Uniqueness on the true physical source follows from the actual weak
implicit graph after the compact-affine limits of both discs. The
relative class is unnecessary for this local step. -/
theorem normalizedTrineDisc_eqOn_eventually [CompleteSpace T] (i : Fin 3)
    (J : T → SmoothAlmostComplexStructure triangleModel TrineProduct) (s : ℕ → T)
    (hs : Tendsto s atTop (𝓝 0))
    (Jc : T × V → V →L[ℝ] V)
    (hJc : ∀ t x, Jc (t, x) = (J t).chartPushforward (axialAffineChart i).toOpenPartialHomeomorph x)
    (hC : ContDiff ℝ 1 (discStructureCorrection Jc))
    (h₀ : ∀ x, discStructureCorrection Jc (0, x) = 0)
    (a : T → TrineSplitPlane) (ha : ContDiffAt ℝ 1 a 0) (ha₀ : a 0 = 0)
    (u v : (n : ℕ) → HolomorphicDisc triangleModel triangle (J (s n)))
    (hU : ∀ᶠ n in atTop, MapsTo (u n).val closedDisc (axialAffineChart i).source ∧
      MapsTo (v n).val closedDisc (axialAffineChart i).source)
    (hu : ∀ᶠ n in atTop,
      markedBoundaryReadout i (axialAffineChart i ((u n).val 1) - triangleDiscCoordinates i 1) = a (s n) ∧
      markedCentreContact i (axialAffineChart i ((u n).val 0)) = 0)
    (hv : ∀ᶠ n in atTop,
      markedBoundaryReadout i (axialAffineChart i ((v n).val 1) - triangleDiscCoordinates i 1) = a (s n) ∧
      markedCentreContact i (axialAffineChart i ((v n).val 0)) = 0)
    (hju : ∀ k : ℕ, TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (axialAffineChart i ∘ (u n).val) closedDisc)
      (iteratedFDerivWithin ℝ k (triangleDiscCoordinates i) closedDisc) atTop closedDisc)
    (hjv : ∀ k : ℕ, TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (axialAffineChart i ∘ (v n).val) closedDisc)
      (iteratedFDerivWithin ℝ k (triangleDiscCoordinates i) closedDisc) atTop closedDisc) :
    ∀ᶠ n in atTop, EqOn (u n).val (v n).val closedDisc := by
  obtain ⟨x, -, -, -, hx⟩ := exists_trinePinnedWeakBranch hq i (discStructureCorrection Jc) hC h₀ a ha ha₀
  obtain ⟨xu, hxu, hru⟩ := sobolev_of_affineJetSequence hq i J s u (hU.mono fun _ hn ↦ hn.1) hju
    Jc hJc hC.continuous a hu
  obtain ⟨xv, hxv, hrv⟩ := sobolev_of_affineJetSequence hq i J s v (hU.mono fun _ hn ↦ hn.2) hjv
    Jc hJc hC.continuous a hv
  filter_upwards [(hs.prodMk_nhds hxu).eventually hx, (hs.prodMk_nhds hxv).eventually hx, hru, hrv, hU]
    with n hgu hgv bu bv hm z hz
  have he : xu n = xv n := (hgu.1 bu.1).symm.trans (hgv.1 bv.1)
  have hrep : representativeL hq (xu n).val (⟨z, hz⟩ : K) =
      representativeL hq (xv n).val (⟨z, hz⟩ : K) :=
    congrArg (fun x : boundaryMapSet hq (triangleChartLagrangian i) ↦ representativeL hq x.val ⟨z, hz⟩) he
  exact (axialAffineChart i).injOn (hm.1 hz) (hm.2 hz) (by
    simpa only [bu.2, bv.2] using hrep)

end JainFirst.PaperFaithful.Pearl2.Incidence
