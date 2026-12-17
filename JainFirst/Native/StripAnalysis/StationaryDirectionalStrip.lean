module

public import JainFirst.Native.StripAnalysis.StripDirectionalGauge
public import JainFirst.Native.StripAnalysis.StripSourceTranslation
public import JainFirst.Native.BlockF2FibreTransport
import all JainFirst.Native.BlockF2FibreTransport
import all JainFirst.Native.BlockF2WeightGauge
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-! The actual positive and negative stationary strip inverses at the
selected weight imply constant directional inverses at that same weight. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

local notation "RefPlanes" B => (fun (side : Bool) (_ : ℝ) ↦ B side)
local notation "Y[" p "]" => StripLp (E := E) p

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The stationary constant principal symbol acts on the original
weighted triple before any longitudinal deformation. -/
def constantStripJetSymbol (J : E →L[ℝ] E) : Lp (Jet →L[ℝ] E) ∞ ν :=
  (memLp_top_const (μ := ν) (stripPrincipalJet J)).toLp (fun _ ↦ stripPrincipalJet J)

theorem constantStripJetSymbol_ae (J : E →L[ℝ] E) :
    ∀ᵐ z ∂ν, ∀ j : Jet, constantStripJetSymbol J z j = j.2.1 + J j.2.2 := by
  filter_upwards [(memLp_top_const (μ := ν) (stripPrincipalJet J)).coeFn_toLp] with z hz j
  exact (congrArg (fun B : Jet →L[ℝ] E ↦ B j) hz).trans rfl

theorem stripJetOperator_constantStripJetSymbol (δ : ℝ) (B : Bool → Submodule ℝ E) (J : E →L[ℝ] E) :
    stripJetOperator δ (RefPlanes B) p (constantStripJetSymbol J) =
      stripConstantPrincipal J δ (RefPlanes B) p := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [stripJetOperator_ae δ (RefPlanes B) p (constantStripJetSymbol J) x,
    stripConstantPrincipal_ae J δ (RefPlanes B) p x, constantStripJetSymbol_ae J] with z h₁ h₂ h₃
  rw [h₁,h₂,h₃]

variable (B : Bool → Submodule ℝ E) (J : E →L[ℝ] E) (a : ℝ)

local notation "W0" => StripW1p 0 (RefPlanes B) p
local notation "A" => constantStripJetSymbol J
local notation "D" => stripJetOperator 0 (RefPlanes B) p (stripDirectionalSymbol A a)

private theorem directionalStationary_shift (c : ℝ) (x : W0) :
    D (translateStripSource (RefPlanes B) c p x) = nativeStripTranslateLp p c (D x) := by
  let u : W0 := translateStripSource (RefPlanes B) c p x
  have hm := (measurePreserving_nativeStripShift c).quasiMeasurePreserving
  have hD := stripJetOperator_ae 0 (RefPlanes B) p (stripDirectionalSymbol A a)
  have hF := stripDirectionalSymbol_ae A a
  have hK := constantStripJetSymbol_ae J
  apply Lp.ext
  filter_upwards [hD u,hm.ae_eq_comp (hD x),translateStripSource_ae (RefPlanes B) c p x,
    nativeStripTranslateLp_ae p c (D x),hF,hm.ae hF,hK,hm.ae hK] with z hU hT hx hy hS hS' hC hC'
  change u.val z = x.val (z+(c,0)) at hx
  change D x (z+(c,0)) = stripDirectionalSymbol A a (z+(c,0)) (x.val (z+(c,0))) at hT
  rw [hU,hy,hT,hx,hS,hS',hC,hC']

private theorem directionalStationary_injective
    (hMinus : (stripConstantPrincipal J (-|a|) (RefPlanes B) p).IsInvertible) : Injective D := by
  have ha : |-a| ≤ 0 - -|a| := by simp
  let S := stripDirectionalSource 0 (-|a|) (-a) ha (RefPlanes B) p
  let T := stripDirectionalTarget (E := E) 0 (-|a|) (-a) ha p
  have hSymbol : ∀ᵐ z ∂ν, ∀ v : E, stripDirectionalSymbol A a z (0,v,0) = v := by
    filter_upwards [stripDirectionalSymbol_ae A a,constantStripJetSymbol_ae J] with z hz hA v
    simp only [hz,hA,map_zero,add_zero,smul_zero,sub_zero]
  have h := stripJetOperator_directional 0 (-|a|) (-a) ha (RefPlanes B) p
    (stripDirectionalSymbol A a) hSymbol
  rw [stripDirectionalSymbol_neg_cancel,stripJetOperator_constantStripJetSymbol] at h
  obtain ⟨e,he⟩ := hMinus
  intro x y hxy
  apply stripDirectionalSource_injective 0 (-|a|) (-a) ha (RefPlanes B) p
  apply e.injective
  have ex := DFunLike.congr_fun h x
  have ey := DFunLike.congr_fun h y
  exact (DFunLike.congr_fun he (S x)).trans (ex.trans ((congrArg T hxy).trans
    (ey.symm.trans (DFunLike.congr_fun he (S y)).symm)))

private theorem directionalStationary_bounded_preimages
    (hPlus : (stripConstantPrincipal J |a| (RefPlanes B) p).IsInvertible) :
    ∃ K ≥ (0 : ℝ), ∀ (y : Y[p]) (N : ℝ), 0 ≤ N →
      (∀ᵐ z ∂ν, N < |z.1| → y z = 0) →
      ∃ x : W0, D x = y ∧ ‖x‖ ≤ K * ‖y‖ := by
  have ha : |a| ≤ |a|-0 := by simp
  let S := stripDirectionalSource |a| 0 a ha (RefPlanes B) p
  let T := stripDirectionalTarget (E := E) |a| 0 a ha p
  have hSymbol : ∀ᵐ z ∂ν, ∀ v : E, A z (0,v,0) = v := by
    filter_upwards [constantStripJetSymbol_ae J] with z hz v
    simp only [hz,map_zero,add_zero]
  have h := stripJetOperator_directional |a| 0 a ha (RefPlanes B) p A hSymbol
  rw [stripJetOperator_constantStripJetSymbol] at h
  obtain ⟨e,he⟩ := hPlus
  let K := (1+|a|)*‖e.symm.toContinuousLinearMap‖
  refine ⟨K,by positivity,fun y N hN hSupp ↦ ?_⟩
  let c := if 0 ≤ a then N else -N
  let y' := nativeStripTranslateLp p (-c) y
  let u := e.symm y'
  have hU : stripConstantPrincipal J |a| (RefPlanes B) p u = y' := by
    rw [← he]
    exact e.apply_symm_apply y'
  have hT : T y' = y' := by
    have hm := (measurePreserving_nativeStripShift (-c)).quasiMeasurePreserving
    apply Lp.ext
    filter_upwards [stripDirectionalTarget_ae |a| 0 a ha p y',
      nativeStripTranslateLp_ae p (-c) y,hm.ae hSupp] with z hT hy hs
    rw [hT,hy]
    change N < |z.1-c| → y (z+(-c,0)) = 0 at hs
    by_cases hFar : N < |z.1-c|
    · rw [hs hFar,smul_zero]
    · have hb := abs_le.mp (le_of_not_gt hFar)
      have hOne : stripDirectionalRatio |a| 0 a z = 1 := by
        rw [stripDirectionalRatio]
        rw [← Real.exp_zero]
        apply congrArg Real.exp
        by_cases hPos : 0 ≤ a
        · have hc : c = N := ite_eq_left hPos
          rw [hc] at hb
          have hz : 0 ≤ z.1 := by linarith [hb.1]
          rw [abs_of_nonneg hPos,abs_of_nonneg hz]
          ring
        · have hc : c = -N := ite_eq_right hPos
          rw [hc] at hb
          have hz : z.1 ≤ 0 := by linarith [hb.2]
          rw [abs_of_nonpos (le_of_not_ge hPos),abs_of_nonpos hz]
          ring
      rw [hOne,one_smul]
  have hSol : D (S u) = y' := by
    have hRead := DFunLike.congr_fun h u
    change D (S u) = T (stripConstantPrincipal J |a| (RefPlanes B) p u) at hRead
    rwa [hU,hT] at hRead
  let x : W0 := translateStripSource (RefPlanes B) c p (S u)
  refine ⟨x,?_,?_⟩
  · change D (translateStripSource (RefPlanes B) c p (S u)) = y
    rw [directionalStationary_shift p B J a c,hSol, nativeStripTranslateLp_neg_cancel]
  · calc
      ‖x‖ = ‖S u‖ := norm_translateStripSource_apply (RefPlanes B) c p _
      _ ≤ (1+|a|)*‖u‖ := (S.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (norm_stripDirectionalSource_le |a| 0 a ha (RefPlanes B) p) (norm_nonneg _))
      _ ≤ (1+|a|)*(‖e.symm.toContinuousLinearMap‖*‖y'‖) :=
        mul_le_mul_of_nonneg_left (e.symm.toContinuousLinearMap.le_opNorm y') (by positivity)
      _ = K*‖y‖ := by
        rw [show ‖y'‖ = ‖y‖ from (nativeStripTranslateLp p (-c)).norm_map y]
        dsimp only [K]
        ring

private def windowCutoff (n : ℕ) (z : Point) : ℝ := min 1 (max 0 ((n:ℝ)+1-|z.1|))

private theorem continuous_windowCutoff (n : ℕ) : Continuous (windowCutoff n) := by
  unfold windowCutoff
  fun_prop

private theorem windowCutoff_nonneg (n : ℕ) (z : Point) : 0 ≤ windowCutoff n z :=
  le_min zero_le_one (le_max_left _ _)

private theorem windowCutoff_norm (n : ℕ) (z : Point) : |windowCutoff n z| ≤ 1 := by
  rw [abs_of_nonneg (windowCutoff_nonneg n z)]
  exact min_le_left _ _

private def windowTarget (n : ℕ) (y : Y[p]) : Y[p] :=
  stripScalarL p (windowCutoff n) (continuous_windowCutoff n) 1 (windowCutoff_norm n) y

private theorem windowTarget_ae (n : ℕ) (y : Y[p]) :
    windowTarget p n y =ᵐ[ν] fun z ↦ windowCutoff n z • y z :=
  stripScalarL_ae p _ (continuous_windowCutoff n) 1 (windowCutoff_norm n) y

private theorem windowTarget_support (n : ℕ) (y : Y[p]) :
    ∀ᵐ z ∂ν, (n : ℝ)+1 < |z.1| → windowTarget p n y z = 0 := by
  filter_upwards [windowTarget_ae p n y] with z hz hs
  rw [hz,windowCutoff,max_eq_left (by linarith : (n:ℝ)+1-|z.1| ≤ 0),min_eq_right zero_le_one,zero_smul]

private theorem windowTarget_tendsto (hp : p ≠ ∞) (y : Y[p]) :
    Tendsto (fun n : ℕ ↦ windowTarget p n y) atTop (𝓝 y) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := ν) (C := 1) hp
    (f := fun n z ↦ windowCutoff n z • y z) (g := y)
    (Eventually.of_forall fun n ↦ (Lp.aestronglyMeasurable (windowTarget p n y)).congr (windowTarget_ae p n y))
    (Lp.memLp y) ?_ ?_).congr fun n ↦
      eLpNorm_congr_ae ((windowTarget_ae p n y).sub EventuallyEq.rfl).symm
  · apply Eventually.of_forall
    intro n
    apply ae_of_all
    intro z
    rw [ENNReal.coe_one,one_mul,← ofReal_norm,← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have he : windowCutoff n z • y z-y z = (windowCutoff n z-1) • y z := by rw [sub_smul,one_smul]
    have h₁ : windowCutoff n z ≤ 1 := min_le_left _ _
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h₁)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [windowCutoff_nonneg n z])
  · apply ae_of_all
    intro z
    obtain ⟨N,hN⟩ := exists_nat_ge |z.1|
    apply tendsto_atTop_of_eventually_const (i₀ := N)
    intro n hn
    have hle : |z.1| ≤ (n:ℝ) := hN.trans (Nat.cast_le.mpr hn)
    rw [windowCutoff,min_eq_left ((show 1 ≤ (n:ℝ)+1-|z.1| by linarith).trans (le_max_right _ _)),one_smul]

/-- The genuine directional model at the already selected coefficient
`a` is invertible whenever both signed stationary weights are. -/
theorem stationaryDirectionalStrip_isInvertible [CompleteSpace E] (hp : p ≠ (∞ : ℝ≥0∞))
    (hPlus : (stripConstantPrincipal J |a| (RefPlanes B) p).IsInvertible)
    (hMinus : (stripConstantPrincipal J (-|a|) (RefPlanes B) p).IsInvertible) : (D).IsInvertible := by
  let : CompleteSpace W0 := Submodule.topologicalClosure.completeSpace _
  have hj := directionalStationary_injective p B J a hMinus
  obtain ⟨K,hK,hLift⟩ := directionalStationary_bounded_preimages p B J a hPlus
  have hOnto : Surjective D := by
    intro y
    let g (n : ℕ) := windowTarget p n y
    have hG := windowTarget_tendsto p hp y
    obtain ⟨x,hx⟩ := Classical.axiomOfChoice (fun n ↦
      hLift (g n) ((n:ℝ)+1) (by positivity) (windowTarget_support p n y))
    have hBound (m n : ℕ) : dist (x m) (x n) ≤ K*dist (g m) (g n) := by
      let N := max ((m:ℝ)+1) ((n:ℝ)+1)
      have hSupp : ∀ᵐ z ∂ν, N < |z.1| → (g m-g n) z = 0 := by
        filter_upwards [Lp.coeFn_sub (g m) (g n),windowTarget_support p m y,windowTarget_support p n y]
          with z hz hm hn hs
        rw [hz,Pi.sub_apply,hm ((le_max_left _ _).trans_lt hs),hn ((le_max_right _ _).trans_lt hs),sub_zero]
      obtain ⟨u,hu,hN⟩ := hLift (g m-g n) N (by dsimp [N]; positivity) hSupp
      have he : x m-x n = u := hj (by rw [map_sub,(hx m).1,(hx n).1,hu])
      rwa [dist_eq_norm,dist_eq_norm,he]
    have hC : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (Tendsto.cauchySeq hG)
        (ε/(K+1)) (div_pos hε (by positivity))
      refine ⟨N,fun m hm n hn ↦ (hBound m n).trans_lt ?_⟩
      calc K * dist (g m) (g n) ≤ (K+1)*dist (g m) (g n) := by gcongr; linarith
        _ < (K+1)*(ε/(K+1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
        _ = ε := by field_simp
    obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hC
    refine ⟨u,tendsto_nhds_unique ?_ hG⟩
    exact (((D).continuous.tendsto u).comp hu).congr (fun n ↦ (hx n).1)
  exact ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hj) (LinearMap.range_eq_top.mpr hOnto),rfl⟩

end JainFirst.Native.StripAnalysis
