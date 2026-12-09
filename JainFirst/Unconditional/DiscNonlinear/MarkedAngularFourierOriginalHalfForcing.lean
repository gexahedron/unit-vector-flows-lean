module

public import JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierReflectedStrongJets
import all JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierReflectedStrongJets
public import JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierCutoffPackets
public import JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierHalfMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The true forcing on the two open sheets is H = ux + i uθ and its
conjugate. The right jet at π need not equal the original half jet.
Only the values of the original radial derivative, never of uθ, are
proved real at the rays. The scalar field, its retained weight and the
unreflected physical moment are unchanged. -/

@[expose] public noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Interval Topology ComplexConjugate
namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff
local notation "τ" => (2 * Real.pi : ℝ)
local notation "Ang" => AddCircle τ
local notation "K" => Icc (0:ℝ) Real.pi
local instance : Fact (0 < τ) := ⟨by positivity⟩
local notation "Pθ" => (@AddCircle.haarAddCircle τ _)

/-- Boundary reality of the radial derivative follows on the given radial apron. -/
private theorem actualForce_realRadial {a b x:ℝ} (hx:x∈Ioo a b)
    (u ux:ℝ→ℂ) (hr:HasDerivAt u (ux x) x)
    (hreal:∀ y∈Ioo a b,conj (u y)=u y) : conj (ux x)=ux x := by
  let cj:ℂ→L[ℝ]ℂ:=Complex.conjCLE.toContinuousLinearMap
  have hc : HasDerivAt (fun y=>conj (u y)) (conj (ux x)) x :=
    cj.hasFDerivAt.comp_hasDerivAt x hr
  apply (hc.congr_of_eventuallyEq _).unique hr
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (hreal y hy).symm

/-- This invokes the certified original value readback. The formula at π
is deliberately the reflected formula, not equality with the lower jet. -/
private theorem actualForce_sector {f g:ℝ→ℂ} (hf:ContinuousOn f K)
    (h₀:conj (f 0)=f 0) (hπ:conj (f Real.pi)=f Real.pi) {θ:ℝ} (hθ:θ∈Ico (0:ℝ) τ) :
    (markedReflectBundle f (θ:Ang) + Complex.I * markedReflectAngularJet g (θ:Ang)) =
      if θ<Real.pi then f θ+Complex.I*g θ else conj (f (τ-θ)+Complex.I*g (τ-θ)) := by
  have hj : markedReflectAngularJet g (θ:Ang)=
      (if θ<Real.pi then g θ else -conj (g (τ-θ))) :=
    AddCircle.liftIco_zero_coe_apply hθ
  rw [reflectBundle_eval hf h₀ hπ hθ,hj]
  unfold markedReflectSectorValue
  by_cases h : θ<Real.pi
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h,map_add,map_mul,Complex.conj_I,mul_neg,neg_mul]

/-- At each original retained x, recover BOTH half-forcing sheets, interval
integrability, the real (not merely L²) fourth-mass readback, and Haar L⁴.
The two row equalities are exactly two projections of the scalar Core producer. -/
theorem markedAngular_actual_half_forcing {R a b x:ℝ}
    (hx:x∈Icc (-R/2) (R/2)) (hap:Icc (-R/2) (R/2)⊆Ioo a b)
    (U:MarkedAngularRadialCore (R/2)) (u ux uθ:ℝ→ℝ→ℂ)
    (hcx:ContinuousOn (ux x) K) (hcθ:ContinuousOn (uθ x) K)
    (hdr:∀ θ∈K,HasDerivAt (fun y=>u y θ) (ux x θ) x)
    (hreal:∀ y∈Ioo a b,conj (u y 0)=u y 0 ∧ conj (u y Real.pi)=u y Real.pi)
    (hxrow:U.hx x=markedReflectBundle (ux x)) (hθrow:U.hθ x=markedReflectAngularJet (uθ x)) :
    let F:Ang→ℂ:=(U.hx x:Ang→ℂ)+Complex.I • U.hθ x
    let H:ℝ→ℂ:=fun θ=>ux x θ+Complex.I*uθ x θ
    (∀ θ∈Ioo (0:ℝ) Real.pi,F (θ:Ang)=H θ) ∧
    (∀ θ∈Ioo Real.pi τ,F (θ:Ang)=conj (H (τ-θ))) ∧
    MemLp F 4 Pθ ∧
    IntervalIntegrable (fun θ:ℝ=>‖F (θ:Ang)‖^4) volume 0 Real.pi ∧
    IntervalIntegrable (fun θ:ℝ=>‖F (θ:Ang)‖^4) volume Real.pi τ ∧
    IntervalIntegrable (fun θ=>‖H θ‖^4) volume 0 Real.pi ∧
    (∫ θ:Ang,‖F θ‖^4 ∂Pθ)=Real.pi⁻¹*(∫ θ in (0:ℝ)..Real.pi,‖H θ‖^4) := by
  let F:Ang→ℂ:=(U.hx x:Ang→ℂ)+Complex.I • U.hθ x
  let H:ℝ→ℂ:=fun θ=>ux x θ+Complex.I*uθ x θ
  change (∀ θ∈Ioo (0:ℝ) Real.pi,F (θ:Ang)=H θ) ∧ _
  have hx0:=actualForce_realRadial (hap hx) (fun y=>u y 0) (fun y=>ux y 0)
    (hdr 0 ⟨le_rfl,Real.pi_pos.le⟩) (fun y hy=>(hreal y hy).1)
  have hxπ:=actualForce_realRadial (hap hx) (fun y=>u y Real.pi) (fun y=>ux y Real.pi)
    (hdr Real.pi ⟨Real.pi_pos.le,le_rfl⟩) (fun y hy=>(hreal y hy).2)
  have allChart (z:ℝ) (hz:z∈Ico (0:ℝ) τ) :
      F (z:Ang)=if z<Real.pi then H z else conj (H (τ-z)) := by
    change U.hx x (z:Ang)+Complex.I*U.hθ x (z:Ang)=_
    rw [hxrow,hθrow]
    exact actualForce_sector hcx hx0 hxπ hz
  have hp:Real.pi≤τ:=by linarith [Real.pi_pos]
  have low (z:ℝ) (hz:z∈Ioo (0:ℝ) Real.pi):F (z:Ang)=H z :=
    (allChart z ⟨hz.1.le,lt_of_lt_of_le hz.2 hp⟩).trans (ite_eq_left hz.2)
  have high (z:ℝ) (hz:z∈Ioo Real.pi τ):F (z:Ang)=conj (H (τ-z)) :=
    (allChart z ⟨Real.pi_pos.le.trans hz.1.le,hz.2⟩).trans (ite_eq_right (not_lt.mpr hz.1.le))
  have hc:ContinuousOn H K:=hcx.add (continuousOn_const.mul hcθ)
  obtain ⟨B,hB⟩:=isCompact_Icc.bddAbove_image hc.norm
  have bound (z:ℝ) (hz:z∈K):‖H z‖≤B:=hB (mem_image_of_mem _ hz)
  have fbound (q:Ang):‖F q‖≤B := by
    let z:=AddCircle.equivIco τ 0 q
    have hz : (z:ℝ)∈Ico (0:ℝ) τ:=by simpa only [zero_add] using z.property
    have eq:((z:ℝ):Ang)=q:=AddCircle.coe_equivIco
    rw [←eq,allChart _ hz]
    by_cases h:(z:ℝ)<Real.pi
    · rw [ite_eq_left h]; exact bound _ ⟨hz.1,h.le⟩
    · rw [ite_eq_right h,Complex.norm_conj]
      exact bound _ ⟨by linarith [hz.2],by linarith [le_of_not_gt h]⟩
  have hx' : x∈Icc (-(R/2)) (R/2):=by simpa only [neg_div] using hx
  have fm:AEStronglyMeasurable F Pθ:=(Lp.aestronglyMeasurable (U.H₂ x)).congr (U.H₂ae x hx')
  have mem : MemLp F 4 Pθ:=MemLp.of_bound fm B (Eventually.of_forall fbound)
  have intH:IntervalIntegrable (fun θ=>‖H θ‖^4) volume 0 Real.pi:=
    ContinuousOn.intervalIntegrable_of_Icc Real.pi_pos.le (hc.norm.pow 4)
  have int₁:IntervalIntegrable (fun θ:ℝ=>‖F (θ:Ang)‖^4) volume 0 Real.pi := by
    apply intH.congr_uIoo
    rw [uIoo_of_le Real.pi_pos.le]
    intro θ hθ
    change ‖H θ‖^4 = ‖F (θ:Ang)‖^4
    rw [low θ hθ]
  have sub:MapsTo (fun θ:ℝ=>τ-θ) (Icc Real.pi τ) K := fun z hz=>
    ⟨sub_nonneg.mpr hz.2,by linarith [hz.1]⟩
  have back:ContinuousOn (fun θ:ℝ=>‖H (τ-θ)‖^4) (Icc Real.pi τ):=
    ((hc.comp (continuous_const.sub continuous_id).continuousOn sub).norm).pow 4
  have int₂:IntervalIntegrable (fun θ:ℝ=>‖F (θ:Ang)‖^4) volume Real.pi τ := by
    apply (ContinuousOn.intervalIntegrable_of_Icc hp back).congr_uIoo
    rw [uIoo_of_le hp]
    intro θ hθ
    change ‖H (τ-θ)‖^4 = ‖F (θ:Ang)‖^4
    rw [high θ hθ,Complex.norm_conj]
  exact ⟨low,high,mem,int₁,int₂,intH,markedAngular_reflected_fourth_mass F H low high int₁ int₂⟩

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_actual_half_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_actual_half_forcing
