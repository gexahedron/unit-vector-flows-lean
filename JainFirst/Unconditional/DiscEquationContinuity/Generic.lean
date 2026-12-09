module

public import JainFirst.Pairwise.NativeOrdinaryTwistedEquationBanach

/-! Uniform C1 continuity of a literal equation identified with the
original smooth Banach model on an open parameter neighbourhood. -/
@[expose] public noncomputable section
open Filter Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Topology
namespace JainFirst.Unconditional.DiscEquationContinuity
open JainFirst.Analysis JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Uniform
variable {Q X Y : Type} [TopologicalSpace Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Uniform parameter convergence of both the literal values and their
actual Frechet derivatives on one full ball of the fixed source. -/
def UniformStateC1On (F : Q → X → Y) (N : Set Q) (ρ : ℝ) : Prop :=
  ∀ q₀ ∈ N, ∀ e > (0 : ℝ), ∀ᶠ q in 𝓝[N] q₀,
    ∀ x ∈ ball (0 : X) ρ, dist (F q x) (F q₀ x) < e ∧
      dist (fderiv ℝ (F q) x) (fderiv ℝ (F q₀) x) < e

theorem UniformStateC1On.continuousOn_fderiv_zero {F : Q → X → Y} {N : Set Q} {ρ : ℝ}
    (h : UniformStateC1On F N ρ) (hρ : 0 < ρ) :
    ContinuousOn (fun q ↦ fderiv ℝ (F q) (0 : X)) N := by
  intro q₀ hq₀
  apply Metric.tendsto_nhds.2
  intro e he
  exact (h q₀ hq₀ e he).mono fun _ he' ↦ (he' 0 (mem_ball_self hρ)).2

/-- Shrinking leaves the same equation, gauges and parameter window. -/
theorem UniformStateC1On.mono {F : Q → X → Y} {N : Set Q} {ρ ρ' : ℝ}
    (h : UniformStateC1On F N ρ) (hρ : ρ' ≤ ρ) : UniformStateC1On F N ρ' := by
  intro q₀ hq₀ e he
  exact (h q₀ hq₀ e he).mono fun q hq x hx ↦ hq x (ball_subset_ball hρ hx)
/-- A fixed target density isometry preserves uniform C1 continuity of
both the values and the actual derivative in the original target norm. -/
theorem UniformStateC1On.postcomp_isometry
    {Y' : Type} [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    {F : Q → X → Y} {N : Set Q} {ρ : ℝ}
    (h : UniformStateC1On F N ρ)
    (hDiff : ∀ q ∈ N, ∀ x ∈ ball (0 : X) ρ, DifferentiableAt ℝ (F q) x)
    (L : Y ≃ₗᵢ[ℝ] Y') :
    UniformStateC1On (fun q x ↦ L (F q x)) N ρ := by
  let C := L.toContinuousLinearEquiv.toContinuousLinearMap
  let P : (X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Y') := C.postcomp X
  have hP : ‖P‖ ≤ 1 := C.norm_postcomp_le.trans L.toLinearIsometry.norm_toContinuousLinearMap_le
  have hBound (A B : X →L[ℝ] Y) : dist (C.comp A) (C.comp B) ≤ dist A B := by
    change dist (P A) (P B) ≤ dist A B
    rw [dist_eq_norm, ← map_sub]
    calc
      ‖P (A-B)‖ ≤ 1 * ‖A-B‖ := P.le_of_opNorm_le hP _
      _ = dist A B := by rw [one_mul,dist_eq_norm]
  have hDeriv {q : Q} (hq : q ∈ N) {x : X} (hx : x ∈ ball (0 : X) ρ) :
      fderiv ℝ (fun x ↦ L (F q x)) x = C.comp (fderiv ℝ (F q) x) :=
    (C.hasFDerivAt.comp x (hDiff q hq x hx).hasFDerivAt).fderiv
  intro q₀ hq₀ e he
  filter_upwards [h q₀ hq₀ e he,self_mem_nhdsWithin] with q hq hqN x hx
  constructor
  · simpa only [L.dist_map] using (hq x hx).1
  · rw [hDeriv hqN hx,hDeriv hq₀ hx]
    exact (hBound _ _).trans_lt (hq x hx).2
end Uniform

section Model
variable {Q X Z V : Type} [TopologicalSpace Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

/-- A continuous coefficient/reader/offset parameter and a local literal
identity yield smooth state maps and uniform C1 parameter continuity.
The model retains its actual offset; it need not vanish at state zero. -/
theorem exists_uniformC1_of_restoredModel
    {G H : Z × V → V →L[ℝ] V} {U : Set Z} {r : ℝ}
    (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : V) r))
    (hH : ContDiffOn ℝ ∞ H (U ×ˢ ball (0 : V) r))
    (p : Q → RestoredBanachParameter X Z V) (q₀ : Q)
    (N₀ : Set Q) (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hN₀ : IsOpen N₀) (hq₀ : q₀ ∈ N₀) (hp : ContinuousOn p N₀)
    (hp₀ : (p q₀,0) ∈ restoredParameterDomain U r)
    (F : Q → X → StripLp (E := V) 4)
    (hEq : ∀ q ∈ N₀, ∀ x ∈ ball (0 : X) ρ₀,
      (p q,x) ∈ restoredParameterDomain U r →
      F q x = restoredBanachEquation G H U r hG.continuousOn hH.continuousOn (p q,x)) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set Q),
      IsOpen N ∧ q₀ ∈ N ∧ N ⊆ N₀ ∧ ρ ≤ ρ₀ ∧
      (∀ q ∈ N, ∀ x ∈ ball (0 : X) ρ, ContDiffAt ℝ ∞ (F q) x) ∧
      UniformStateC1On F N ρ := by
  let L : RestoredBanachParameter X Z V × X → StripLp (E := V) 4 :=
    restoredBanachEquation G H U r hG.continuousOn hH.continuousOn
  obtain ⟨η,hη,hProd,hMod⟩ := exists_uniform_restoredBanachEquation hU hG hH (p q₀) hp₀
  let N := N₀ ∩ p ⁻¹' ball (p q₀) η
  have hN : IsOpen N := hp.isOpen_inter_preimage hN₀ isOpen_ball
  have hBase : q₀ ∈ N := ⟨hq₀,mem_ball_self hη⟩
  let ρ := min ρ₀ η
  have hρ : 0 < ρ := lt_min hρ₀ hη
  have hX {x : X} (hx : x ∈ ball (0 : X) ρ) : x ∈ ball (0 : X) η :=
    ball_subset_ball (min_le_right ρ₀ η) hx
  have hEq' {q : Q} (hq : q ∈ N) : EqOn (F q) (fun x ↦ L (p q,x)) (ball (0 : X) ρ) := by
    intro x hx
    exact hEq q hq.1 x (ball_subset_ball (min_le_left ρ₀ η) hx) (hProd ⟨hq.2,hX hx⟩)
  have hDerivative {q : Q} (hq : q ∈ N) {x : X} (hx : x ∈ ball (0 : X) ρ) :
      fderiv ℝ (F q) x = fderiv ℝ (fun x ↦ L (p q,x)) x :=
    ((hEq' hq).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)).fderiv_eq
  have hSmooth {q : Q} (hq : q ∈ N) {x : X} (hx : x ∈ ball (0 : X) ρ) :
      ContDiffAt ℝ ∞ (F q) x := by
    have hpt : (p q,x) ∈ restoredParameterDomain U r := hProd ⟨hq.2,hX hx⟩
    have hc := (contDiffOn_restoredBanachEquation (X := X) hU hG hH).contDiffAt
      ((isOpen_restoredParameterDomain (X := X) (V := V) hU r).mem_nhds hpt)
    have hs : ContDiffAt ℝ ∞ (fun x ↦ L (p q,x)) x :=
      hc.comp x (contDiffAt_const.prodMk contDiffAt_id)
    exact hs.congr_of_eventuallyEq ((hEq' hq).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))
  refine ⟨ρ,hρ,N,hN,hBase,fun _ h ↦ h.1,min_le_left _ _,
    fun _ hq _ hx ↦ hSmooth hq hx,?_⟩
  intro q₁ hq₁ e he
  obtain ⟨k,hk,hClose⟩ := hMod e he
  have hpN : ContinuousOn p N := hp.mono (fun _ h ↦ h.1)
  have hpk := Metric.tendsto_nhds.1 (hpN q₁ hq₁) k hk
  filter_upwards [hpk,self_mem_nhdsWithin] with q hqclose hq x hx
  rw [hEq' hq hx,hEq' hq₁ hx,hDerivative hq hx,hDerivative hq₁ hx]
  exact hClose (p q) hq.2 (p q₁) hq₁.2 hqclose x (hX hx)
end Model
end JainFirst.Unconditional.DiscEquationContinuity
