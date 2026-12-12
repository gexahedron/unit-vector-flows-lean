module

public import JainFirst.Floer.ContinuationPlanarCollar
public import JainFirst.Floer.ContinuationEnds
public import JainFirst.Floer.FixedHamiltonianContinuation
public import JainFirst.Pairwise.HamiltonianImageContinuationClassArea
public import JainFirst.StripEnergyClass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.BigOperators.Fin
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.ContinuationPlanarCollar
import all JainFirst.Floer.ContinuationCurvature
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.PlanarGraphContinuation

/-!
# The scalar correction for a fixed continuation problem

The area is the limit of actual full-width windows with the planar lower
collar. The ordered levels share their full endpoint paths. The two
integrals on the transition are taken in different dimensions. Both
limits allow a finite exceptional set, before any energy equality.

In these strip coordinates the input is at positive infinity. The
Hamiltonian correction is the input integral minus the output integral
minus the length curvature. Subtracting the collar also subtracts its
primitive difference, even on a level with constant clock one.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Interval Manifold Topology

namespace JainFirst.Floer.FixedTransition

open PlanarGraphContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "Plane" => ℝ × ℝ
local notation "PathM" => C(ChordInterval, M)
local notation "Projection" => C^∞⟮I, M; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯

/-- A fixed graph at either end of the transition. Constant clocks are allowed. -/
def ClockEnds (ρ : ℝ → ℝ) (R l r : ℝ) : Prop :=
  (∀ s < -R, ρ s = l) ∧ (∀ s, R < s → ρ s = r)

private theorem ClockEnds.zero_deriv {ρ : ℝ → ℝ} {R l r s : ℝ}
    (h : ClockEnds ρ R l r) (hs : s ∉ Icc (-R) R) : deriv ρ s = 0 := by
  by_cases a : -R ≤ s
  · have b : R < s := lt_of_not_ge (fun c ↦ hs ⟨a, c⟩)
    have h' : ρ =ᶠ[𝓝 s] (fun _ ↦ r) :=
      eventually_of_mem (isOpen_Ioi.mem_nhds b) (fun x hx ↦ h.2 x hx)
    rw [h'.deriv_eq, deriv_const']
  · have h' : ρ =ᶠ[𝓝 s] (fun _ ↦ l) :=
      eventually_of_mem (isOpen_Iio.mem_nhds (lt_of_not_ge a)) (fun x hx ↦ h.1 x hx)
    rw [h'.deriv_eq, deriv_const']

/-- The area functional uses the same reference graph on every level.
For an ordinary compact comparison take the clock identically zero. -/
def collaredArea (π : Projection) (σ₀ σ₁ ρ : ℝ → ℝ)
    (u : ContinuationStrip D lower upper input output) : ℝ :=
  limUnder atTop (fun n : ℕ ↦
    (∫ z in Icc (-(n : ℝ)) (n : ℝ) ×ˢ Icc (0 : ℝ) 1,
      stripSymplecticAreaDensity form (stripMap u.map) z) +
      collarArea σ₀ σ₁ ρ (u.lowerCoordinate π) (-(n : ℝ)) n)

/-- An endpoint value includes its clock, its Hamiltonian and its full chord. -/
def endpoint (π : Projection) (σ₀ σ₁ : ℝ → ℝ) (t : ℝ)
    (K : ℝ → M → ℝ) (p : PathM) : ℝ :=
  continuationEndIntegral K p - t * primitive σ₀ σ₁ (π (p (chordParameter 0))).1

/-- The two integrals supported in the transition window. -/
def transition (π : Projection) (σ₀ σ₁ ρ : ℝ → ℝ)
    (u : ContinuationStrip D lower upper input output) : ℝ :=
  (∫ s : ℝ, deriv ρ s * primitive σ₀ σ₁ (u.lowerCoordinate π s)) -
    ∫ z in openStrip, D.curvature z (stripMap u.map z)

variable {σ₀ σ₁ ρ : ℝ → ℝ} {R l r : ℝ} {Hm Hp : ℝ → M → ℝ}

private theorem collar_limit (π : Projection)
    (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    (hρ : ContDiff ℝ 1 ρ) (h : ClockEnds ρ R l r)
    (u : ContinuationStrip D lower upper input output)
    {a b : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n ↦ collarArea σ₀ σ₁ ρ (u.lowerCoordinate π) (a n) (b n)) atTop
      (𝓝 (r * primitive σ₀ σ₁ (π (input (chordParameter 0))).1 -
          l * primitive σ₀ σ₁ (π (output (chordParameter 0))).1 -
          ∫ s : ℝ, deriv ρ s * primitive σ₀ σ₁ (u.lowerCoordinate π s))) := by
  have hc : Continuous (fun t : ChordInterval ↦
      primitive σ₀ σ₁ (π (u.map (t, chordParameter 0))).1) :=
    (continuous_primitive h₀.continuous h₁.continuous).comp
      (π.contMDiff.continuous.comp
        (u.map.continuous.comp (continuous_id.prodMk continuous_const))).fst
  have hi := (hc.tendsto chordFinish).comp (stripParameter_tendsto_atTop.comp hb)
  have ho := (hc.tendsto chordStart).comp (stripParameter_tendsto_atBot.comp ha)
  simp only [Function.comp_def, u.atInput, u.atOutput] at hi ho
  apply (((hi.const_mul r).sub (ho.const_mul l)).sub_const
    (∫ s : ℝ, deriv ρ s * primitive σ₀ σ₁ (u.lowerCoordinate π s))).congr'
  filter_upwards [ha.eventually (eventually_lt_atBot (-R)), hb.eventually (eventually_gt_atTop R),
    ha.eventually (eventually_le_atBot 0), hb.eventually (eventually_ge_atTop 0)]
    with n han hbn ha' hb'
  rw [u.planar_collarArea_eq π h₀ h₁ hρ, h.1 _ han, h.2 _ hbn, correction,
    intervalIntegral.integral_of_le (ha'.trans hb'), ← integral_Icc_eq_integral_Ioc]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (a n) (b n))
      (f := fun s ↦ deriv ρ s * primitive σ₀ σ₁ (u.lowerCoordinate π s)) (fun s hs ↦ by
    have hout : s ∉ Icc (-R) R := fun hmem ↦
      hs ⟨han.le.trans hmem.1, hmem.2.trans hbn.le⟩
    rw [h.zero_deriv hout, zero_mul])]
  rfl

variable [FiniteDimensional ℝ E]

/-- The physical correction at the original ends follows from the native
energy and collar identities, with no supplied area or energy limit. -/
theorem correction_eq (hω : form.IsNondegenerate) (π : Projection)
    (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    (hρ : ContDiff ℝ 1 ρ) (h : ClockEnds ρ R l r)
    (he : D.CylindricalEnds R Hm Hp)
    (hHm : Continuous (uncurry Hm)) (hHp : Continuous (uncurry Hp))
    (u : ContinuationStrip D lower upper input output) :
    u.energy - collaredArea π σ₀ σ₁ ρ u =
      endpoint π σ₀ σ₁ r Hp input - endpoint π σ₀ σ₁ l Hm output +
        transition π σ₀ σ₁ ρ u := by
  have hb : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hb
  have hw := u.tendsto_integral_symplecticArea_full_windows_with_curvature hω he hHm hHp ha hb
  have hc := collar_limit π h₀ h₁ hρ h u ha hb
  rw [collaredArea, (hw.add hc).limUnder_eq]
  unfold endpoint transition
  ring

omit [FiniteDimensional ℝ E] in
private theorem window_limit {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] {μ : Measure X}
    {S A Z : Set X} (hS : MeasurableSet S) (hvol : μ S ≠ ⊤)
    (hSA : S ⊆ A) (hA : IsCompact A) (hZ : μ Z = 0)
    {C : Set M} (hC : IsCompact C)
    (f : X → M → ℝ) (hf : Continuous (uncurry f))
    (v : ℕ → X → M) (u : X → M)
    (hv : ∀ n, Continuous (v n)) (hc : ∀ n, MapsTo (v n) S C)
    (ht : ∀ x ∈ S, x ∉ Z → Tendsto (fun n ↦ v n x) atTop (𝓝 (u x))) :
    Tendsto (fun n ↦ ∫ x in S, f x (v n x) ∂μ) atTop
      (𝓝 (∫ x in S, f x (u x) ∂μ)) := by
  obtain ⟨B, hB⟩ := (hA.prod hC).exists_bound_of_continuousOn hf.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) (fun n ↦ ?_)
    (integrableOn_const hvol) (fun n ↦ ?_) ?_
  · exact (hf.comp (continuous_id.prodMk (hv n))).aestronglyMeasurable
  · exact ae_restrict_of_forall_mem hS fun x hx ↦ hB (x, v n x) ⟨hSA hx, hc n hx⟩
  · filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae
      (measure_eq_zero_iff_ae_notMem.mp hZ)] with x hx hx'
    exact (hf.tendsto (x, u x)).comp (tendsto_const_nhds.prodMk_nhds (ht x hx hx'))

omit [FiniteDimensional ℝ E] in
private theorem transition_limit (π : Projection)
    (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    (hρ : ContDiff ℝ 1 ρ) (h : ClockEnds ρ R l r)
    (he : D.CylindricalEnds R Hm Hp)
    (v : ℕ → ContinuationStrip D lower upper input output)
    {x y : PathM} (u : ContinuationStrip D lower upper x y)
    {C : Set M} (hC : IsCompact C) (hc : ∀ n, MapsTo (stripMap (v n).map) closedStrip C)
    {Z : Set Plane} (hZ : Z.Finite)
    (ht : ∀ z ∈ closedStrip, z ∉ Z →
      Tendsto (fun n ↦ stripMap (v n).map z) atTop (𝓝 (stripMap u.map z))) :
    Tendsto (fun n ↦ transition π σ₀ σ₁ ρ (v n)) atTop
      (𝓝 (transition π σ₀ σ₁ ρ u)) := by
  let W := Icc (-R) R
  let S := W ×ˢ Ioo (0 : ℝ) 1
  let A := W ×ˢ Icc (0 : ℝ) 1
  have hw : IsCompact W := isCompact_Icc
  have hA : IsCompact A := hw.prod isCompact_Icc
  have hSA : S ⊆ A := prod_mono subset_rfl Ioo_subset_Icc_self
  have hclosed : S ⊆ closedStrip := fun _ hz ↦ (hSA hz).2
  have hzero : volume Z = 0 := by
    rw [Measure.volume_eq_prod]
    exact hZ.measure_zero _
  have hcurv := window_limit (measurableSet_Icc.prod measurableSet_Ioo)
    (ne_of_lt ((measure_mono hSA).trans_lt hA.measure_lt_top)) hSA hA hzero hC
    D.curvature D.continuous_curvature (fun n ↦ stripMap (v n).map) (stripMap u.map)
    (fun n ↦ (v n).continuous_stripMap) (fun n ↦ (hc n).mono_left hclosed)
    (fun z hz ↦ ht z (hclosed hz))
  have hsupp (w : Plane → M) :
      (∫ z in openStrip, D.curvature z (w z)) = ∫ z in S, D.curvature z (w z) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (show MeasurableSet openStrip from (isOpen_Ioo.preimage continuous_snd).measurableSet)
      (show S ⊆ openStrip from fun _ hz ↦ hz.2)
    exact fun z hz ↦ he.curvature_eq_zero (fun h' ↦ hz.2 ⟨h', hz.1⟩) (w z)
  let F (s : ℝ) (x : M) := deriv ρ s * primitive σ₀ σ₁ (π x).1
  have hF : Continuous (uncurry F) :=
    ((hρ.continuous_deriv le_rfl).comp continuous_fst).mul
      ((continuous_primitive h₀.continuous h₁.continuous).comp
        (π.contMDiff.continuous.comp continuous_snd).fst)
  have hlo (s : ℝ) : (s, (0 : ℝ)) ∈ closedStrip := ⟨le_rfl, zero_le_one⟩
  have hline := window_limit measurableSet_Icc hw.measure_lt_top.ne subset_rfl hw
    ((hZ.image Prod.fst).measure_zero volume) hC F hF
    (fun n s ↦ stripMap (v n).map (s, 0)) (fun s ↦ stripMap u.map (s, 0))
    (fun n ↦ (v n).continuous_stripMap.comp (continuous_id.prodMk continuous_const))
    (fun n s _ ↦ hc n (hlo s))
    (fun s _ hs ↦ ht (s, 0) (hlo s) (fun hz ↦ hs ⟨(s, 0), hz, rfl⟩))
  have hline_supp (w : Plane → M) :
      (∫ s : ℝ, F s (w (s, 0))) = ∫ s in W, F s (w (s, 0)) := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    simp only [F, h.zero_deriv hs, zero_mul]
  change Tendsto (fun n ↦ (∫ s : ℝ, F s (stripMap (v n).map (s, 0))) -
      ∫ z in openStrip, D.curvature z (stripMap (v n).map z)) atTop
    (𝓝 ((∫ s : ℝ, F s (stripMap u.map (s, 0))) -
      ∫ z in openStrip, D.curvature z (stripMap u.map z)))
  simp only [hsupp, hline_supp]
  exact hline.sub hcurv

private theorem adjacent_sum {n : ℕ} (a : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (a i.succ - a i.castSucc) = a (Fin.last n) - a 0 := by
  rw [Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_succ a, Fin.sum_univ_castSucc a]

/-- A fixed comparison and its matched chain have the same limiting correction.
The index and extraction hypotheses supply the levels and convergence.
No index estimate, class comparison or absence of concentration is needed
for this implication. The chain is ordered from negative to positive length,
so the input of level `i` is the output of the next level. -/
theorem fixed_transition_integral (hω : form.IsNondegenerate)
    (π : Projection) (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    {n : ℕ} (j : Fin n)
    (data : Fin n → ContinuationData form)
    (lo hi : Fin n → ChordInterval → Set M)
    (path : Fin (n + 1) → PathM)
    (K : Fin (n + 1) → ℝ → M → ℝ)
    (t : Fin (n + 1) → ℝ) (clock : Fin n → ℝ → ℝ)
    (hK : ∀ i, Continuous (uncurry (K i)))
    (hclock : ∀ i, ContDiff ℝ 1 (clock i))
    (hw : ∀ i, ClockEnds (clock i) R (t i.castSucc) (t i.succ))
    (hend : ∀ i, (data i).CylindricalEnds R (K i.castSucc) (K i.succ))
    (hauto : ∀ i, i ≠ j → ∀ z x, (data i).hamiltonian (z, x) = K i.castSucc z.2 x)
    (hflat : ∀ i, i ≠ j → ∀ s, clock i s = t i.castSucc)
    (hsource : (data j).CylindricalEnds R (K 0) (K (Fin.last n)))
    (hbase : ClockEnds (clock j) R (t 0) (t (Fin.last n)))
    (v : ℕ → ContinuationStrip (data j) (lo j) (hi j) (path (Fin.last n)) (path 0))
    (u : ∀ i : Fin n, ContinuationStrip (data i) (lo i) (hi i) (path i.succ) (path i.castSucc))
    {C : Set M} (hC : IsCompact C) (hc : ∀ m, MapsTo (stripMap (v m).map) closedStrip C)
    {Z : Set Plane} (hZ : Z.Finite)
    (ht : ∀ z ∈ closedStrip, z ∉ Z →
      Tendsto (fun m ↦ stripMap (v m).map z) atTop (𝓝 (stripMap (u j).map z))) :
    Tendsto (fun m ↦ (v m).energy - collaredArea π σ₀ σ₁ (clock j) (v m)) atTop
      (𝓝 (∑ i, ((u i).energy - collaredArea π σ₀ σ₁ (clock i) (u i)))) := by
  let a (i : Fin (n + 1)) := endpoint π σ₀ σ₁ (t i) (K i) (path i)
  let b (i : Fin n) := transition π σ₀ σ₁ (clock i) (u i)
  have hsum : ∑ i, b i = b j := by
    refine Finset.sum_eq_single_of_mem j (Finset.mem_univ _) ?_
    intro i _ hij
    have hcst : clock i = fun _ ↦ t i.castSucc := funext (hflat i hij)
    unfold b transition
    rw [hcst, (data i).integral_curvature_eq_zero_of_fixed_hamiltonian (hauto i hij)]
    simp
  have hchain : ∑ i, ((u i).energy - collaredArea π σ₀ σ₁ (clock i) (u i)) =
      a (Fin.last n) - a 0 + b j := by
    calc
      _ = ∑ i : Fin n, (a i.succ - a i.castSucc + b i) := by
        exact Finset.sum_congr rfl fun i _ ↦ correction_eq hω π h₀ h₁ (hclock i)
          (hw i) (hend i) (hK i.castSucc) (hK i.succ) (u i)
      _ = _ := by rw [Finset.sum_add_distrib, adjacent_sum, hsum]
  rw [hchain]
  have ht' := transition_limit π h₀ h₁ (hclock j) hbase hsource v (u j) hC hc hZ ht
  apply (ht'.const_add (a (Fin.last n) - a 0)).congr'
  exact Eventually.of_forall fun m ↦
    (correction_eq hω π h₀ h₁ (hclock j) hbase hsource (hK 0) (hK _) (v m)).symm

end JainFirst.Floer.FixedTransition
