module

public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndGlobal
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndInverse
public import JainFirst.Analysis.CompactCompatiblePrincipalPath
public import JainFirst.Native.StripAnalysis.PrincipalHomotopy
public import JainFirst.Native.StripAnalysis.CompactPerturbation
import all JainFirst.Native.BlockF2CompatibleStripInverse
import all JainFirst.Analysis.CompactCompatiblePrincipalPath

/-!
# Index reduction without stationary principal tails

Cayley contraction of the actual compactified compatible principal remains
Fredholm along the whole homotopy because each full limiting time path is
independently invertible. No entire end is replaced by a constant before
constructing the Fredholm path. The weighted comparison is made afterwards.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Pairwise

open Analysis Floer NativeInterface.V2 Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal stripConstantPrincipal_ae
  exists_smallWeight_stripConstantPrincipal_isInvertible)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (V →L[ℝ] V)
local notation "Jet" => (V × V × V)
local notation "Symbol" => (Jet →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private def qClosed : C(Point, Square) :=
  ⟨fun z ↦ (stripParameter z.1, chordParameter z.2),
    (Floer.continuous_stripParameter.comp continuous_fst).prodMk
      ((continuous_projIcc (h := zero_le_one)).comp continuous_snd)⟩

omit [FiniteDimensional ℝ V] in
private theorem fixedBoundary_compact_timePath_diff (f : C(Square, Endo))
    (b : Bool) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s in tail b, ∀ t : ℝ,
      ‖f (stripParameter s, chordParameter t) - f (side b, chordParameter t)‖ ≤ ε := by
  have hTail : Tendsto stripParameter (tail b) (𝓝 (side b)) := by
    cases b
    · exact stripParameter_tendsto_atBot
    · exact stripParameter_tendsto_atTop
  have hCur := f.curry.continuous.continuousAt.tendsto.comp hTail
  have hBall : ∀ᶠ g : C(ChordInterval, Endo) in 𝓝 (f.curry (side b)),
      dist g (f.curry (side b)) < ε := Metric.ball_mem_nhds (f.curry (side b)) hε
  filter_upwards [hCur.eventually hBall] with s hs
  intro t
  rw [← dist_eq_norm]
  exact ((ContinuousMap.dist_apply_le_dist (f := f.curry (stripParameter s))
    (g := f.curry (side b)) (chordParameter t)).trans_lt hs).le

/-- The actual closed-strip operator and a compatible constant principal on
the unchanged moving trace planes have the same unweighted Fredholm index.
The two original homogeneous time paths need not equal each other, and need
not be constant along a single end. -/
theorem cobordismFixedBoundary_index_eq_constant_of_compactHomotopy
    (actualForm : SymplecticForm V) (Jstar : AlmostComplexStructure V) (hStar : actualForm.Compatible Jstar)
    (J : C(Square, AlmostComplexStructure V)) (hComp : ∀ q, actualForm.Compatible (J q))
    (P : Planes) (Q : Bool → Bool → Submodule ℝ V)
    (hP : ∀ b s, actualForm.IsLagrangian (P b s)) (hQ : ∀ d b, actualForm.IsLagrangian (Q d b))
    (hTrans : ∀ d, Disjoint (Q d false) (Q d true))
    (Proj : Bool → ℝ → Endo) (ProjEnd : Bool → Bool → Endo)
    (hProj : ∀ b, ContDiff ℝ ∞ (Proj b))
    (hRange : ∀ b s, (Proj b s).range = P b s) (hRangeEnd : ∀ d b, (ProjEnd d b).range = Q d b)
    (hProjId : ∀ b s v, Proj b s (Proj b s v) = Proj b s v)
    (hProjEndId : ∀ d b v, ProjEnd d b (ProjEnd d b v) = ProjEnd d b v)
    {r : ℝ} (hr : 0 < r)
    (hProjRate : ∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
      ‖Proj b s - ProjEnd d b‖ + ‖deriv (Proj b) s‖ ≤ C * Real.exp (-r * |s|))
    (hJS : ContDiffOn ℝ ∞ (fun z : Point ↦ (J (stripParameter z.1, chordParameter z.2)).toLinearMap.toContinuousLinearMap)
      closedStrip)
    (S : Point → Endo) (hSc : ContinuousOn S openStrip)
    (hS : ∃ C ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖S z‖ ≤ C * Real.exp (-r * |z.1|))
    (M : Lp Symbol ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ v : Jet,
      M z v = v.2.1 + (J (stripParameter z.1, chordParameter z.2)).toLinearMap.toContinuousLinearMap v.2.2 + S z v.1) :
    (stripJetOperator 0 P 4 M).IsFredholm ∧
      (stripConstantPrincipal Jstar.toLinearMap.toContinuousLinearMap 0 P 4).IsFredholm ∧
      (stripJetOperator 0 P 4 M).index = (stripConstantPrincipal Jstar.toLinearMap.toContinuousLinearMap 0 P 4).index := by
  classical
  let AC := compactCompatiblePrincipalPath hStar J hComp
  let E (a : unitInterval) := compactCompatiblePrincipalCoefficient hStar J hComp a
  let Jc (a : unitInterval) (z : Point) := AC a (qClosed z)
  have hEvalEq (a : unitInterval) (q : Square) :
      E a q = (AC a q).toLinearMap.toContinuousLinearMap := by rfl
  let jet (K : Endo) : Symbol := stripCRJetCoefficient K 0
  have hJet : Continuous jet :=
    (continuous_const.add (continuous_id.clm_comp continuous_const)).add continuous_const
  let sym (a : unitInterval) : C(Square, Symbol) :=
    ⟨fun p ↦ jet (E a p), hJet.comp (E a).continuous⟩
  have hEc : Continuous E := continuous_compactCompatiblePrincipalCoefficient hStar J hComp
  have hEval : Continuous (fun p : unitInterval × Square ↦ E p.1 p.2) :=
    continuous_eval.comp ((hEc.comp continuous_fst).prodMk continuous_snd)
  have hsym : Continuous sym := ContinuousMap.continuous_of_continuous_uncurry _ (hJet.comp hEval)
  let bcf (a : unitInterval) : Point →ᵇ Symbol := (BoundedContinuousFunction.mkOfCompact (sym a)).compContinuous qClosed
  have hbcf : Continuous bcf := (BoundedContinuousFunction.continuous_compContinuous qClosed).comp
    ((ContinuousMap.isometryEquivBoundedOfCompact Square Symbol).continuous.comp hsym)
  let A (a : unitInterval) := BoundedContinuousFunction.toLpTop ν ℝ (bcf a)
  have hA : Continuous A := (BoundedContinuousFunction.toLpTop ν ℝ).continuous.comp hbcf
  have hAE (a : unitInterval) : ∀ᵐ z ∂ν, ∀ v : Jet, A a z v = v.2.1 + E a (qClosed z) v.2.2 := by
    filter_upwards [BoundedContinuousFunction.coeFn_toLpTop ν (𝕜 := ℝ) (bcf a)] with z hz
    intro v
    change A a z = bcf a z at hz
    rw [hz]
    change stripCRJetCoefficient (E a (qClosed z)) 0 v = _
    simp [stripCRJetCoefficient_apply]
  have hME (a : unitInterval) : ∀ᵐ z ∂ν, ∀ v : Jet,
      A a z v = v.2.1 + stripAlmostComplexPrincipal (Jc a) z v.2.2 + (0 : Point → Endo) z v.1 := by
    filter_upwards [hAE a] with z hz
    intro v
    change A a z v = v.2.1 + (AC a (qClosed z)).toLinearMap.toContinuousLinearMap v.2.2 + (0 : Endo) v.1
    rw [← hEvalEq, zero_apply, add_zero]
    exact hz v
  let c : StripTransverseModel V := ⟨actualForm, Jstar, Q false false, Q false true, hStar,
    hQ false false, hQ false true, hTrans false⟩
  obtain ⟨ε, hε, hC⟩ := exists_smallWeight_stripConstantPrincipal_isInvertible hStar
    (hQ false false) (hQ false true) (hTrans false)
  have hCI : (stripConstantPrincipal (c.principal 0) 0 c.planes 4).IsInvertible :=
    hC 0 (by simpa only [abs_zero] using hε)
  have hFred (a : unitInterval) : (stripJetOperator 0 P 4 (A a)).IsFredholm := by
    have hJs : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal (Jc a)) closedStrip :=
      contDiffOn_compactCompatiblePrincipalPullback hStar J hComp qClosed hJS a
    let Jp := stripAlmostComplexPrincipal (Jc a)
    let J₀ (d : Bool) (t : ℝ) := AC a (side d, chordParameter t)
    let K (d : Bool) (z : Point) := E a (side d, chordParameter z.2)
    let Q' (d b : Bool) (_ : ℝ) := Q d b
    have hJp : ContinuousOn Jp openStrip := hJs.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
    let e := BoundedContinuousFunction.mkOfCompact (E a)
    have hb : ∃ B ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖Jp z‖ ≤ B :=
      ⟨‖e‖, norm_nonneg e, fun z _ ↦ e.norm_coe_le_norm (qClosed z)⟩
    have hEnds (d : Bool) : ∃ F : CobordismFixedBoundaryTimeEndFrame d 0 r P Jp, F.planes = Q' d := by
      have hc : Continuous (fun t : ℝ ↦ E a (side d, chordParameter t)) :=
        (E a).continuous.comp (continuous_const.prodMk (continuous_projIcc (h := zero_le_one)))
      obtain ⟨M₀, hM₀, ε', hε', hI⟩ := exists_cobordismFixedBoundary_timeEndInvertible actualForm (J₀ d)
        (fun t _ ↦ compactCompatiblePrincipalPath_compatible hStar J hComp a (side d,chordParameter t))
        hc.continuousOn (hQ d false) (hQ d true) (hTrans d)
      have hI' : (stripJetOperator 0 (Q' d) 4 M₀).IsInvertible := by
        have HE : (fun b : Bool ↦ fun _ : ℝ ↦ if b = true then Q d true else Q d false) = Q' d := by
          funext b s
          cases b <;> rfl
        rw [← HE]
        exact hI 0 (by simpa only [abs_zero] using hε')
      exact exists_cobordismFixedBoundary_timeEndFrame d 0 hr P (Q' d) Jp (K d) Proj (ProjEnd d)
        hRange (fun b _ ↦ hRangeEnd d b) hProjId (hProjEndId d) hProj (hProjRate d) hJp
        (hc.comp continuous_snd).continuousOn hb
        ⟨‖e‖, norm_nonneg e, fun z _ ↦ e.norm_coe_le_norm (side d,chordParameter z.2)⟩
        (fun ε' hε' ↦ (fixedBoundary_compact_timePath_diff (E a) d ε' hε').mono
          (fun _ hs t _ ↦ hs t)) M₀ hM₀ hI'
    choose H _ using hEnds
    exact cobordismFixedBoundary_timeEnd_isFredholm_of_frames 0 le_rfl c actualForm (P false 0) (hP false 0)
      P (Jc a) 0 hJs (fun z _ ↦ compactCompatiblePrincipalPath_compatible hStar J hComp a (qClosed z))
      hP Proj hProj hRange (A a) (hME a) hb continuousOn_const hr
      ⟨0, le_rfl, fun _ _ ↦ by simp⟩ H hCI
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let : CompleteSpace (StripW1p 0 P 4) := Submodule.topologicalClosure.completeSpace _
  have hI := ((continuous_stripJetOperator 0 P 4).comp hA).index_eq_of_preconnectedSpace hFred 1 0
  change (stripJetOperator 0 P 4 (A 1)).index = (stripJetOperator 0 P 4 (A 0)).index at hI
  have hZero : stripJetOperator 0 P 4 (A 0) = stripConstantPrincipal Jstar.toLinearMap.toContinuousLinearMap 0 P 4 := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    filter_upwards [stripJetOperator_ae 0 P 4 (A 0) x, hME 0,
      stripConstantPrincipal_ae Jstar.toLinearMap.toContinuousLinearMap 0 P 4 x] with z hop hs hconst
    rw [hop, hs, hconst]
    have hEq : Jc 0 z = Jstar := compactCompatiblePrincipalPath_zero hStar J hComp (qClosed z)
    simp [stripAlmostComplexPrincipal, hEq]
  have hZeroF := hFred 0
  rw [hZero] at hZeroF hI
  obtain ⟨B, hB, hDecay⟩ := hS
  have ho : MeasurableSet openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
  have hBound : ∀ᵐ z ∂ν, ‖S z‖ ≤ B := Floer.openStrip_ae.mono (fun z hz ↦ (hDecay z hz).trans
    (mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (abs_nonneg _)))))
  let hLp := memLp_top_of_bound (hSc.aestronglyMeasurable ho) B hBound
  let SLp := hLp.toLp S
  have hSLp : (SLp : Point → Endo) =ᵐ[ν] S := hLp.coeFn_toLp
  have hFdiff : ∀ᵐ z ∂ν, M z - A 1 z = (SLp z).comp (ContinuousLinearMap.fst ℝ V (V × V)) := by
    filter_upwards [hM, hAE 1, hSLp] with z hMz hAz hz
    apply ContinuousLinearMap.ext
    intro v
    have H : E 1 (qClosed z) = (J (qClosed z)).toLinearMap.toContinuousLinearMap := by
      rw [hEvalEq]
      exact congrArg (fun J' : AlmostComplexStructure V ↦ J'.toLinearMap.toContinuousLinearMap)
        (compactCompatiblePrincipalPath_one hStar J hComp (qClosed z))
    rw [sub_apply, hMz, hAz, H, hz, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
    change v.2.1 + (J (qClosed z)).toLinearMap.toContinuousLinearMap v.2.2 + S z v.1 -
      (v.2.1 + (J (qClosed z)).toLinearMap.toContinuousLinearMap v.2.2) = S z v.1
    abel
  have hDLp : ∀ᵐ z ∂ν, ‖SLp z‖ ≤ B * Real.exp (-r * |z.1|) := by
    filter_upwards [hSLp, Floer.openStrip_ae] with z hz hzo
    rw [hz]
    exact hDecay z hzo
  let : Fact (1 ≤ ((4 : NNReal) : ℝ≥0∞)) := ⟨by norm_num⟩
  have hCompact := fredholm_index_stripJetOperator_of_exp_decay 0 le_rfl P (p := (4 : NNReal)) (by norm_num)
    M (A 1) SLp hB hr hFdiff hDLp (hFred 1)
  exact ⟨hCompact.1, hZeroF, hCompact.2.trans hI⟩

end JainFirst.Pairwise
