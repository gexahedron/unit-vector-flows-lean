module

public import JainFirst.Unconditional.CompactEndCoverage.Tail
public import JainFirst.Floer.V4.PairExistence.SpatialStripWeakCR
import all JainFirst.Floer.V4.PairExistence.SpatialStripWeakEquation
import all JainFirst.Native.StripAnalysis.Sobolev
import all JainFirst.NativeInterface.V2.StripSpaces
import all JainFirst.Floer.StripDomain
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompact
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain

/-! The solved compact-end increment on the original fixed-boundary tube.
The difference factor is not the equation: the displaced centre contributes
the original offset. No smooth-core realization of the chosen zero is used. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndCoverage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Native.StripAnalysis JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Pairwise.NativeRelativeContinuation JainFirst.Pairwise.NativeSelectedContinuationSection
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.CompactEndFrames JainFirst.Unconditional.CompactEndPhase
  JainFirst.Unconditional.CompactEndResidual JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.MovingEndCoverage
open JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference (full_measure_strip)
open JainFirst.NativeInterface.V2.SpatialStripTube (coordinateWeakDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 400000

local instance compactEndWeakFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E : Type} [Fintype E] {R : RoundTrip E}
  {m : NondegenerateEnd R.base R.lower R.upper} {e : Breaking R} {δ : ℝ}
  {W : JainFirst.Unconditional.CompactEndFrames.Family m e δ}

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

/-- On the exterior both actual coefficients agree, not just their signs.
On the middle the localization is the identity. -/
private theorem actual_unmask (B : Fields W) (l : ℝ) (hl : W.start ≤ l)
    {z : Point} (hz : z ∈ Floer.openStrip)
    {v : Fibre} (hv : v ∈ ball 0 B.r) {σ : ℝ} (hσ : σ ∈ Ioo (-1 : ℝ) 1) :
    B.principal ((W.equation l hl).background z,mask (|e.length| + 2) z (v,σ)) =
        B.principal ((W.equation l hl).background z,v,σ) ∧
      B.zeroth ((W.equation l hl).background z,mask (|e.length| + 2) z (v,σ)) =
        B.zeroth ((W.equation l hl).background z,v,σ) := by
  let T := (W.equation l hl).tube
  let cut := |e.length| + 2
  by_cases hm : z ∈ slab cut
  · have hy : mask cut z (v,σ) = (v,σ) := by rw [mask,restrictIncrement,ite_eq_left hm]
    exact ⟨congrArg (fun y ↦ B.principal ((W.equation l hl).background z,y)) hy,
      congrArg (fun y ↦ B.zeroth ((W.equation l hl).background z,y)) hy⟩
  have hc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have ht : cut < |z.1| := lt_of_not_ge fun hu ↦ hm ⟨abs_le.mp hu,hc⟩
  have hs := mem_sourceTails_of_le_abs ht.le
  have he (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) :
      (R.datum (e.length + u)).ExactOnStripData R.base (sourceTails cut) :=
    compact_exact_local_tails R.forward R.reverse R.bf R.br e.length
      (show e.length + u ∈ Ioo (e.length - 1) (e.length + 1) from
        ⟨by linarith [hu.1],by linarith [hu.2]⟩) R.c
  have h₀ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hv' : v ∈ ball 0 T.radius := by
    rw [show T.radius = W.coefficients.radius from W.radius l hl]
    exact ball_subset_ball B.le hv
  have hJ := ((he 0 h₀).complexStructure _ hs z.2 (T.tube (z,v))).trans
    ((he σ hσ).complexStructure _ hs z.2 (T.tube (z,v))).symm
  rw [show (z.1,z.2) = z from Prod.eta z] at hJ
  have hy : mask cut z (v,σ) = (v,0) := by rw [mask,restrictIncrement,ite_eq_right hm]
  obtain ⟨hp₀,hf₀⟩ := B.native l hl z hz v hv 0 h₀
  obtain ⟨hp,hf⟩ := B.native l hl z hz v hv σ hσ
  rw [hy,hp₀,hf₀,hp,hf]
  refine ⟨?_,T.continuationZerothResidualInFrame_eq_of_exactData (he 0 h₀) (he σ hσ) z hs v⟩
  simp only [SpatialStripTube.continuationPrincipalInFrame,dite_eq_left hv']
  rw [hJ]

/-- Decode the localized jet of this completed coordinate, with the same real
increment in the zeroth slot and no parameter derivative in either first slot. -/
private theorem weak_localized_jet (W : JainFirst.Unconditional.CompactEndFrames.Family m e δ)
    (l : ℝ) (hl : W.start ≤ l) (x : StripW1p δ (W.equation l hl).planes 4) (σ cut : ℝ) :
    localizedJet δ cut (W.equation l hl).planes (x,σ) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
      (mask cut z ((W.equation l hl).tube.fullBoundedValue x z,σ),
        coordinateWeakDerivative x z (1,0),coordinateWeakDerivative x z (0,1)) := by
  filter_upwards [jointJet_ae δ cut x.val σ,(W.equation l hl).tube.fullBoundedValue_ae x]
    with z hj hx
  change jointJet δ cut (x.val,σ) z = _
  rw [hj,hx]
  have cancel (w : Fibre) : Real.exp (δ * |z.1|) • (Real.exp (-δ * |z.1|) • w) = w := by
    simp only [smul_smul,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_smul]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · exact (cancel _).symm
  · change σ * incrementField δ cut z = Real.exp (δ * |z.1|) • restrictIncrement cut z σ
    by_cases hz : z ∈ slab cut <;>
      simp [incrementField,hz,restrictIncrement,smul_eq_mul,mul_comm]
  · change (x.val z).2.1 = Real.exp (δ * |z.1|) • coordinateWeakDerivative x z (1,0)
    simp only [coordinateWeakDerivative,smul_apply,JainFirst.StripGluing.Sobolev.jetDerivativeL_apply,
      one_smul,zero_smul,add_zero,cancel]
  · change (x.val z).2.2 = Real.exp (δ * |z.1|) • coordinateWeakDerivative x z (0,1)
    simp only [coordinateWeakDerivative,smul_apply,JainFirst.StripGluing.Sobolev.jetDerivativeL_apply,
      zero_smul,one_smul,zero_add,cancel]

/-- Every sufficiently late chosen compact-end correction satisfies the actual
weak equation on the closed complex strip. The parameter is the solved shift
of this very state; the fixed physical tube and original weight are unchanged. -/
theorem Tail.eventually_weak_at_actual_increment
    {P : FixedTest W} {hδ : 0 ≤ δ} {M : ℝ} (Q : Tail P hδ M) (B : Fields W) :
    ∀ᶠ l in atTop, ∀ h : Q.start ≤ l,
      let S := W.equation l (P.start_le.trans (Q.start_le.trans h))
      let x := (Q.state l h).1
      let σ := (Q.state l h).2
      (∀ z : Point, ‖(S.tube.fullBoundedValue x z,σ)‖ < B.r) ∧
        IsWeakCauchyRiemannOn 4 complexClosedStrip
          (fun z v ↦ B.principal (S.background (z.re,z.im),v,σ))
          (fun z v ↦ -B.zeroth (S.background (z.re,z.im),v,σ))
          (fun z ↦ S.tube.fullBoundedValue x (z.re,z.im)) := by
  obtain ⟨r,hr,_,_,C,hC,_,_,H⟩ := joint_control W B hδ
  filter_upwards [Q.small (min r B.r / C) (div_pos (lt_min hr B.pos) hC)] with l hs h
  let hl := P.start_le.trans (Q.start_le.trans h)
  let S := W.equation l hl
  let x := (Q.state l h).1
  let σ := (Q.state l h).2
  let cut := |e.length| + 2
  have hsmall (z : Point) : ‖atPoint W l hl z (x,σ)‖ < min r B.r :=
    ((H l hl).bound z (x,σ)).trans_lt ((lt_div_iff₀' hC).mp (hs h))
  have hval (z : Point) : ‖(S.tube.fullBoundedValue x z,σ)‖ < B.r :=
    (lt_min_iff.mp (hsmall z)).2
  have hf := (H l hl).read (x,σ) fun z ↦ (lt_min_iff.mp (hsmall z)).1
  have hzero : W.joint l hl (x,σ) = 0 := (Q.corrected l h).2.2.2.2.1
  have ha : (W.joint l hl (x,σ) : Point → Fibre) =ᵐ[ν] fun _ ↦ 0 := by
    rw [hzero]
    exact Lp.coeFn_zero Fibre 4 ν
  have h₀ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨hval,?_⟩
  apply isWeakCauchyRiemannOn_complexClosedStrip (S.tube.fullBoundedValue x)
    (coordinateWeakDerivative x) (fun z v ↦ B.principal (S.background z,v,σ))
    (fun z v ↦ -B.zeroth (S.background z,v,σ))
    (S.tube.fullBoundedValue x).continuous.continuousOn (S.tube.fullBoundedValue_memLp hδ x)
    (SpatialStripTube.coordinateWeakDerivative_memLp hδ x)
    (S.tube.fullBoundedValue_hasWeakFDeriv hδ x)
  filter_upwards [hf,ha,W.physical l hl 0 S.tube.zero_mem_core 0 h₀,
    weak_localized_jet W l hl x σ cut,full_measure_strip] with z hread haz ho hj hz
  let v := S.tube.fullBoundedValue x z
  have hcenter : W.joint l hl (0,0) z = Real.exp (δ * |z.1|) • B.zeroth (S.background z,0) :=
    ho.trans (congrArg (Real.exp (δ * |z.1|) • ·) (zero_chain W l hl B hz))
  have hm : mask cut z (v,σ) ∈ ball 0 B.r :=
    mem_ball_zero_iff.mpr ((mask_norm cut z (v,σ)).trans_lt (hval z))
  change W.joint l hl (x,σ) z - W.joint l hl (0,0) z =
    jointFactor B.principal B.zeroth (S.background z) (mask cut z (v,σ))
      (localizedJet δ cut S.planes (x,σ) z) at hread
  rw [haz,hcenter,hj,jointFactor_apply B.principal B.zeroth B.pos B.zeroth_smooth
    (B.contains (S.background_mem z)) hm] at hread
  have he := congrArg (· + Real.exp (δ * |z.1|) • B.zeroth (S.background z,0)) hread.symm
  simp only [sub_add_cancel] at he
  have hv : v ∈ ball 0 B.r := mem_ball_zero_iff.mpr ((norm_fst_le (v,σ)).trans_lt (hval z))
  obtain ⟨hg,hf'⟩ := actual_unmask B l hl hz hv (σ := σ) (Q.corrected l h).2.1
  rw [hg,hf'] at he
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp he).resolve_left (Real.exp_pos _).ne')

end JainFirst.Unconditional.CompactEndCoverage

/-- info: 'JainFirst.Unconditional.CompactEndCoverage.Tail.eventually_weak_at_actual_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactEndCoverage.Tail.eventually_weak_at_actual_increment
