module

public import JainFirst.Unconditional.ContinuationCollaredClass.TailConfinement
public import JainFirst.Floer.SignedSquareHomotopy
public import JainFirst.Floer.SignedSquareReflection
public import JainFirst.Floer.SignedSquareReparametrization
public import JainFirst.Floer.StripEndTopology
import all JainFirst.Floer.SignedSquareHomotopy
import all JainFirst.Floer.StripBreakPhysicalCuts

/-!
# Compare retained radial caps with the whole compact tails

Convex interpolation takes place in the same centred linear-boundary chart.
It fixes the constant raw end and the complete attaching path. A fixed
transverse sewing then preserves both full sewn paths, including their
nonconstant lower-band segments.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredClass

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

section ChartHomotopy

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞}
  {x : M} {L₀ L₁ : Set M}
  (G : CenteredBoundaryGeometry ψ x L₀ L₁)
  (F : C(Square, M))
  (hsource : ∀ s t, F (s,t) ∈ ψ.source)
  (hsmall : ∀ s t, ‖ψ (F (s,t))‖ < G.radius)

/-- The coordinate homotopy starts at the retained radial cap and ends
at the entire supplied compact tail. -/
def compactTailBlend (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (F : C(Square, M)) (p : CI × Square) : V :=
  (1 - (p.1 : ℝ)) • (Real.smoothTransition (p.2.1 : ℝ) • ψ (F (1,p.2.2))) +
    (p.1 : ℝ) • ψ (F p.2)

include G hsmall in
theorem compactTailBlend_mem_target (p : CI × Square) :
    compactTailBlend ψ F p ∈ ψ.target := by
  have hrad : Real.smoothTransition (p.2.1 : ℝ) • ψ (F (1,p.2.2)) ∈
      ball (0 : V) G.radius := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (Real.smoothTransition.le_one _)).trans_lt (hsmall 1 p.2.2)
  exact G.ball_subset_target ((convex_ball (0 : V) G.radius) hrad
    (mem_ball_zero_iff.mpr (hsmall p.2.1 p.2.2))
    (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring))

/-- A genuine continuous deformation, constructed in the original chart;
its continuity is not supplied as an input. -/
def compactTailRadialFamily : C(CI × Square, M) where
  toFun p := ψ.symm (compactTailBlend ψ F p)
  continuous_toFun := by
    have h₁ : Continuous (fun p : CI × Square ↦ ψ (F (1,p.2.2))) :=
      ψ.contMDiffOn.continuousOn.comp_continuous
        (F.continuous.comp (continuous_const.prodMk continuous_snd.snd))
        (fun p ↦ hsource 1 p.2.2)
    have h₂ : Continuous (fun p : CI × Square ↦ ψ (F p.2)) :=
      ψ.contMDiffOn.continuousOn.comp_continuous
        (F.continuous.comp continuous_snd) (fun p ↦ hsource p.2.1 p.2.2)
    have hblend : Continuous (compactTailBlend ψ F) := by
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        ((Real.smoothTransition.continuous.comp
          (continuous_subtype_val.comp continuous_snd.fst)).smul h₁)).add
        ((continuous_subtype_val.comp continuous_fst).smul h₂)
    exact ψ.symm.contMDiffOn.continuousOn.comp_continuous hblend
      (compactTailBlend_mem_target G F hsmall)

@[simp] theorem compactTailRadialFamily_zero (s t : CI) :
    compactTailRadialFamily G F hsource hsmall (0,(s,t)) =
      ψ.symm (Real.smoothTransition (s : ℝ) • ψ (F (1,t))) := by
  simp [compactTailRadialFamily, compactTailBlend]

@[simp] theorem compactTailRadialFamily_one (s t : CI) :
    compactTailRadialFamily G F hsource hsmall (1,(s,t)) = F (s,t) := by
  change ψ.symm ((1 - (1 : ℝ)) •
    (Real.smoothTransition (s : ℝ) • ψ (F (1,t))) +
    (1 : ℝ) • ψ (F (s,t))) = _
  simp only [sub_self, zero_smul, zero_add, one_smul]
  exact ψ.left_inv (hsource s t)

/-- Every intermediate cap fixes the original full attaching path. -/
theorem compactTailRadialFamily_attaching (τ t : CI) :
    compactTailRadialFamily G F hsource hsmall (τ,(1,t)) = F (1,t) := by
  change ψ.symm ((1 - (τ : ℝ)) •
    (Real.smoothTransition (1 : ℝ) • ψ (F (1,t))) +
    (τ : ℝ) • ψ (F (1,t))) = _
  rw [Real.smoothTransition.one, one_smul, ← add_smul, sub_add_cancel, one_smul]
  exact ψ.left_inv (hsource 1 t)

/-- The original constant raw centre is fixed throughout the deformation. -/
theorem compactTailRadialFamily_center
    (hcenter : ∀ t, F (0,t) = x) (τ t : CI) :
    compactTailRadialFamily G F hsource hsmall (τ,(0,t)) = x := by
  change ψ.symm ((1 - (τ : ℝ)) •
    (Real.smoothTransition (0 : ℝ) • ψ (F (1,t))) +
    (τ : ℝ) • ψ (F (0,t))) = _
  rw [Real.smoothTransition.zero, zero_smul, smul_zero, hcenter,
    G.center_eq_zero, smul_zero, add_zero, ← G.center_eq_zero]
  exact ψ.left_inv G.center_mem

/-- Each linear boundary plane is preserved by the same chart interpolation. -/
theorem compactTailRadialFamily_side
    {S : Set M} {Q : Submodule ℝ V}
    (hS : ψ.toOpenPartialHomeomorph.IsImage S Q) (t : CI)
    (hF : ∀ s, F (s,t) ∈ S) (τ s : CI) :
    compactTailRadialFamily G F hsource hsmall (τ,(s,t)) ∈ S := by
  apply (hS.symm_apply_mem_iff (compactTailBlend_mem_target G F hsmall (τ,(s,t)))).mpr
  exact Q.add_mem
    (Q.smul_mem _ (Q.smul_mem _ ((hS.apply_mem_iff (hsource 1 t)).mpr (hF 1))))
    (Q.smul_mem _ ((hS.apply_mem_iff (hsource s t)).mpr (hF s)))

end ChartHomotopy

section FixedSewing

variable {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y]

/-- Apply one fixed transverse sewing to an entire homotopy.  Both the
sewing and the transverse reparametrization are held fixed in τ. -/
def sewSquareFamily (S : C(CI × M,Y)) (κ : C(CI,CI))
    (F : C(CI × Square,M)) : C(CI × Square,Y) :=
  ⟨fun p ↦ S (p.2.2,F (p.1,(p.2.1,κ p.2.2))),
    S.continuous.comp (continuous_snd.snd.prodMk
      (F.continuous.comp (continuous_fst.prodMk
        (continuous_snd.fst.prodMk (κ.continuous.comp continuous_snd.snd)))))⟩

/-- A full raw path fixed by the homotopy becomes one fixed full sewn path. -/
theorem sewSquareFamily_fixed_path
    (S : C(CI × M,Y)) (κ : C(CI,CI)) (F : C(CI × Square,M))
    (e : CI) (v : C(CI,M))
    (hv : ∀ τ t, F (τ,(e,t)) = v t) (τ t : CI) :
    sewSquareFamily S κ F (τ,(e,t)) = S (t,v (κ t)) := by
  exact congrArg (fun y ↦ S (t,y)) (hv τ (κ t))

/-- Both horizontal labels pass through the literal boundary values of
the fixed sewing, independently of the homotopy parameter. -/
theorem sewSquareFamily_side
    (S : C(CI × M,Y)) (κ : C(CI,CI)) (F : C(CI × Square,M))
    {L : Set M} {K : Set Y} (t : CI) (hκ : κ t = t)
    (hS : ∀ x ∈ L, S (t,x) ∈ K) (hF : ∀ τ s, F (τ,(s,t)) ∈ L)
    (τ s : CI) : sewSquareFamily S κ F (τ,(s,t)) ∈ K := by
  change S (t,F (τ,(s,κ t))) ∈ K
  rw [hκ]
  exact hS _ (hF τ s)

end FixedSewing

section CompactCoordinates

/-- The compact negative tail, with its original end at zero and the
specified retained slice at one. -/
def negativeTailCoordinate (a : CI) : C(CI,CI) where
  toFun s := ⟨(a : ℝ) * (s : ℝ),
    ⟨mul_nonneg a.property.1 s.property.1,
      (mul_le_of_le_one_right a.property.1 s.property.2).trans a.property.2⟩⟩
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

/-- The positive tail runs from the original end at zero to the specified
slice at one; it will be reversed when added to a whole square. -/
def positiveTailCoordinate (b : CI) : C(CI,CI) where
  toFun s := ⟨1 - (1 - (b : ℝ)) * (s : ℝ), by
    have hb : 0 ≤ 1 - (b : ℝ) := sub_nonneg.mpr b.property.2
    have hprod := mul_le_of_le_one_right hb s.property.2
    have hnonneg := mul_nonneg hb s.property.1
    constructor <;> nlinarith [b.property.1]⟩
  continuous_toFun :=
    (continuous_const.sub (continuous_const.mul continuous_subtype_val)).subtype_mk _

@[simp] theorem negativeTailCoordinate_zero (a : CI) : negativeTailCoordinate a 0 = 0 := by
  apply Subtype.ext
  simp [negativeTailCoordinate]

@[simp] theorem negativeTailCoordinate_one (a : CI) : negativeTailCoordinate a 1 = a := by
  apply Subtype.ext
  simp [negativeTailCoordinate]

@[simp] theorem positiveTailCoordinate_zero (b : CI) : positiveTailCoordinate b 0 = 1 := by
  apply Subtype.ext
  simp [positiveTailCoordinate]

@[simp] theorem positiveTailCoordinate_one (b : CI) : positiveTailCoordinate b 1 = b := by
  apply Subtype.ext
  simp [positiveTailCoordinate]

theorem negativeTailCoordinate_le (a s : CI) : negativeTailCoordinate a s ≤ a :=
  mul_le_of_le_one_right a.property.1 s.property.2

theorem le_positiveTailCoordinate (b s : CI) : b ≤ positiveTailCoordinate b s := by
  change (b : ℝ) ≤ 1 - (1 - (b : ℝ)) * (s : ℝ)
  have := mul_le_of_le_one_right (sub_nonneg.mpr b.property.2) s.property.2
  linarith

variable {M : Type} [TopologicalSpace M]

/-- Literal restriction of the original compact square to a negative tail. -/
def negativeCompactTail (F : C(Square,M)) (a : CI) : C(Square,M) :=
  F.comp (squareLengthReparam (negativeTailCoordinate a))

/-- Literal restriction of the original compact square to a positive tail. -/
def positiveCompactTail (F : C(Square,M)) (b : CI) : C(Square,M) :=
  F.comp (squareLengthReparam (positiveTailCoordinate b))

@[simp] theorem negativeCompactTail_left (F : C(Square,M)) (a t : CI) :
    negativeCompactTail F a (0,t) = F (0,t) := by
  simp [negativeCompactTail, squareLengthReparam]

@[simp] theorem negativeCompactTail_right (F : C(Square,M)) (a t : CI) :
    negativeCompactTail F a (1,t) = F (a,t) := by
  simp [negativeCompactTail, squareLengthReparam]

@[simp] theorem positiveCompactTail_left (F : C(Square,M)) (b t : CI) :
    positiveCompactTail F b (0,t) = F (1,t) := by
  simp [positiveCompactTail, squareLengthReparam]

@[simp] theorem positiveCompactTail_right (F : C(Square,M)) (b t : CI) :
    positiveCompactTail F b (1,t) = F (b,t) := by
  simp [positiveCompactTail, squareLengthReparam]

end CompactCoordinates

section NativeTailControl

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : CI → Set M} {input output : C(CI,M)}
  {ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞}

/-- Physical negative-tail control includes its compactified endpoint and
every original compact coordinate before the cut. -/
theorem compact_negative_tail_in_chart
    (u : ContinuationStrip D lower upper input output)
    (G : CenteredBoundaryGeometry ψ (output chordStart)
      (lower chordStart) (upper chordStart))
    (hend : ∀ t, output t = output chordStart) {a : ℝ}
    (hTail : ∀ s ≤ a, ∀ t ∈ Icc (0 : ℝ) 1,
      stripMap u.map (s,t) ∈ ψ.source ∧ ‖ψ (stripMap u.map (s,t))‖ < G.radius)
    (c : CI) (hc : c ≤ stripParameter a) (t : CI) :
    u.map (c,t) ∈ ψ.source ∧ ‖ψ (u.map (c,t))‖ < G.radius := by
  rcases param_cases c with rfl | rfl | ⟨s,rfl⟩
  · change u.map (chordStart,t) ∈ ψ.source ∧
      ‖ψ (u.map (chordStart,t))‖ < G.radius
    simp only [u.atOutput, hend, G.center_eq_zero, norm_zero]
    exact ⟨G.center_mem,G.radius_pos⟩
  · exact ((V4.stripParameter_val_mem_Ioo a).2.not_ge hc).elim
  · have hs : s ≤ a := stripParameter_strictMono.le_iff_le.mp hc
    simpa only [stripMap, chordParameter, projIcc_of_mem zero_le_one t.property]
      using hTail s hs t t.property

/-- Physical positive-tail control similarly contains the original input
endpoint, with no second compactification or selected chart. -/
theorem compact_positive_tail_in_chart
    (u : ContinuationStrip D lower upper input output)
    (G : CenteredBoundaryGeometry ψ (input chordStart)
      (lower chordFinish) (upper chordFinish))
    (hend : ∀ t, input t = input chordStart) {b : ℝ}
    (hTail : ∀ s, b ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      stripMap u.map (s,t) ∈ ψ.source ∧ ‖ψ (stripMap u.map (s,t))‖ < G.radius)
    (c : CI) (hc : stripParameter b ≤ c) (t : CI) :
    u.map (c,t) ∈ ψ.source ∧ ‖ψ (u.map (c,t))‖ < G.radius := by
  rcases param_cases c with rfl | rfl | ⟨s,rfl⟩
  · exact ((V4.stripParameter_val_mem_Ioo b).1.not_ge hc).elim
  · change u.map (chordFinish,t) ∈ ψ.source ∧
      ‖ψ (u.map (chordFinish,t))‖ < G.radius
    simp only [u.atInput, hend, G.center_eq_zero, norm_zero]
    exact ⟨G.center_mem,G.radius_pos⟩
  · have hs : b ≤ s := stripParameter_strictMono.le_iff_le.mp hc
    simpa only [stripMap, chordParameter, projIcc_of_mem zero_le_one t.property]
      using hTail s hs t t.property

end NativeTailControl

section WholeSubdivision

variable {Y O : Type} [TopologicalSpace Y]

/-- Any three longitudinal restrictions running from the original output
to the first cut, between the cuts, and from the original input back to the
second cut sum to the class of the whole original square.  The last piece
has the original negative orientation, and full transverse paths are fixed. -/
theorem signedSquareClass_three_restrictions
    (L : O → Set Y) (l₀ l₁ : O) (Q : C(Square,Y))
    (hQ₀ : ∀ s, Q (s,0) ∈ L l₀) (hQ₁ : ∀ s, Q (s,1) ∈ L l₁)
    (rN rW rP : C(CI,CI)) (a b : CI)
    (hN₀ : rN 0 = 0) (hN₁ : rN 1 = a)
    (hW₀ : rW 0 = a) (hW₁ : rW 1 = b)
    (hP₀ : rP 0 = 1) (hP₁ : rP 1 = b) :
    signedSquareClass L l₀ l₁ (Q.comp (squareLengthReparam rN))
        (fun s ↦ hQ₀ (rN s)) (fun s ↦ hQ₁ (rN s)) +
      signedSquareClass L l₀ l₁ (Q.comp (squareLengthReparam rW))
        (fun s ↦ hQ₀ (rW s)) (fun s ↦ hQ₁ (rW s)) -
      signedSquareClass L l₀ l₁ (Q.comp (squareLengthReparam rP))
        (fun s ↦ hQ₀ (rP s)) (fun s ↦ hQ₁ (rP s)) =
      signedSquareClass L l₀ l₁ Q hQ₀ hQ₁ := by
  let pN : Path (0 : CI) a := ⟨rN,hN₀,hN₁⟩
  let pW : Path a b := ⟨rW,hW₀,hW₁⟩
  let pP : Path (1 : CI) b := ⟨rP,hP₀,hP₁⟩
  let n := pN.map Q.curry.continuous
  let w := pW.map Q.curry.continuous
  let p := pP.map Q.curry.continuous
  have hn₀ : ∀ s, n s 0 ∈ L l₀ := fun s ↦ hQ₀ (rN s)
  have hn₁ : ∀ s, n s 1 ∈ L l₁ := fun s ↦ hQ₁ (rN s)
  have hw₀ : ∀ s, w s 0 ∈ L l₀ := fun s ↦ hQ₀ (rW s)
  have hw₁ : ∀ s, w s 1 ∈ L l₁ := fun s ↦ hQ₁ (rW s)
  have hp₀ : ∀ s, p s 0 ∈ L l₀ := fun s ↦ hQ₀ (rP s)
  have hp₁ : ∀ s, p s 1 ∈ L l₁ := fun s ↦ hQ₁ (rP s)
  obtain ⟨hnw₀,hnw₁,hnw⟩ :=
    signedSquareClass_path_trans L l₀ l₁ n w hn₀ hn₁ hw₀ hw₁
  obtain ⟨hjoin₀,hjoin₁,hjoin⟩ :=
    signedSquareClass_path_trans L l₀ l₁ (n.trans w) p.symm hnw₀ hnw₁
      (fun s ↦ hp₀ (unitInterval.symm s)) (fun s ↦ hp₁ (unitInterval.symm s))
  have hreverse : signedSquareClass L l₀ l₁ p.symm.toContinuousMap.uncurry
      (fun s ↦ hp₀ (unitInterval.symm s)) (fun s ↦ hp₁ (unitInterval.symm s)) =
      -signedSquareClass L l₀ l₁ p.toContinuousMap.uncurry hp₀ hp₁ :=
    signedSquareClass_length_reverse L l₀ l₁ p.toContinuousMap.uncurry hp₀ hp₁
      ⟨unitInterval.symm,unitInterval.continuous_symm⟩ (by simp) (by simp)
  let path : Path (0 : CI) 1 := (pN.trans pW).trans pP.symm
  have hmap : ((n.trans w).trans p.symm).toContinuousMap.uncurry =
      Q.comp (squareLengthReparam path.toContinuousMap) := by
    change (((pN.map Q.curry.continuous).trans (pW.map Q.curry.continuous)).trans
      (pP.map Q.curry.continuous).symm).toContinuousMap.uncurry = _
    rw [Path.map_symm, ← Path.map_trans, ← Path.map_trans]
    rfl
  have hwhole : signedSquareClass L l₀ l₁
      ((n.trans w).trans p.symm).toContinuousMap.uncurry hjoin₀ hjoin₁ =
      signedSquareClass L l₀ l₁ Q hQ₀ hQ₁ :=
    (signedSquareClass_congr L l₀ l₁ hmap _ _ _ _).trans
      (signedSquareClass_length_reparam L l₀ l₁ Q hQ₀ hQ₁
        path.toContinuousMap path.source path.target)
  rw [hjoin,hnw,hreverse] at hwhole
  have hnmap : n.toContinuousMap.uncurry = Q.comp (squareLengthReparam rN) := by
    apply ContinuousMap.ext
    intro q
    rfl
  have hwmap : w.toContinuousMap.uncurry = Q.comp (squareLengthReparam rW) := by
    apply ContinuousMap.ext
    intro q
    rfl
  have hpmap : p.toContinuousMap.uncurry = Q.comp (squareLengthReparam rP) := by
    apply ContinuousMap.ext
    intro q
    rfl
  rw [signedSquareClass_congr L l₀ l₁ hnmap hn₀ hn₁
      (fun s ↦ hQ₀ (rN s)) (fun s ↦ hQ₁ (rN s)),
    signedSquareClass_congr L l₀ l₁ hwmap hw₀ hw₁
      (fun s ↦ hQ₀ (rW s)) (fun s ↦ hQ₁ (rW s)),
    signedSquareClass_congr L l₀ l₁ hpmap hp₀ hp₁
      (fun s ↦ hQ₀ (rP s)) (fun s ↦ hQ₁ (rP s))] at hwhole
  simpa only [sub_eq_add_neg] using hwhole

end WholeSubdivision

end JainFirst.Unconditional.ContinuationCollaredClass
