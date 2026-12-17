module

public import JainFirst.NativeInterface.Boundary
public import JainFirst.Native.SliceCornerChords
public import JainFirst.Native.BlockGDiscCoordinates
public import JainFirst.StripGluingLocal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import all JainFirst.Floer.Strip
import all JainFirst.Native.GluingCorrectionGraph
import all JainFirst.Native.GluingRecovery
import all JainFirst.StripGluingNewton

/-!
# Pointwise parameter continuity for block strip gluing

The native Newton engine gives unique small slice zeros. Its existing parameter theorem
assumes operator-norm continuity of the inverse. Translations occurring in strip gluing
need not have that property: Schmäschke, arXiv:1606.05327v1, Remark 7.12, PDF page 87.
Uniform boundedness and continuity on each fixed vector suffice instead.

The private analytic lemmas prove this weaker parameter theorem. The public block
adapter below has the frozen `EndGluingAcceptance` conclusion. Geometric representation,
recovery of every nearby strip, gauge separation, class addition, and convergence of
the neck parameter are explicit hypotheses; this file does not discharge them.
In particular, no topology or convergence relation is chosen to make gluing true.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.BlockG

section Analytic

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P]

private theorem continuousWithinAt_apply_pointwise
    (Q : P → F →L[ℝ] E) (v : P → F) (U : Set P) {p : P} {H : ℝ}
    (hQ : ∀ q ∈ U, ‖Q q‖ ≤ H)
    (hfixed : ContinuousWithinAt (fun q ↦ Q q (v p)) U p)
    (hv : ContinuousWithinAt v U p) :
    ContinuousWithinAt (fun q ↦ Q q (v q)) U p := by
  have hbound : ∀ᶠ q in 𝓝[U] p,
      ‖Q q (v q) - Q p (v p)‖ ≤
        H * ‖v q - v p‖ + ‖Q q (v p) - Q p (v p)‖ := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    calc
      ‖Q q (v q) - Q p (v p)‖ ≤
          ‖Q q (v q) - Q q (v p)‖ + ‖Q q (v p) - Q p (v p)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ H * ‖v q - v p‖ + ‖Q q (v p) - Q p (v p)‖ := by
        rw [← map_sub]
        exact add_le_add_left ((Q q).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (hQ q hq) (norm_nonneg _))) _
  have hz : Tendsto (fun q ↦ H * ‖v q - v p‖ + ‖Q q (v p) - Q p (v p)‖)
      (𝓝[U] p) (𝓝 0) := by
    simpa using ((hv.sub_const (v p)).norm.const_mul H).add
      (hfixed.sub_const (Q p (v p))).norm
  change Tendsto _ _ _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hz

private theorem continuousWithinAt_slice_zeros_pointwise
    (f : P → E → F) (D : P → E →L[ℝ] F) (Q : P → F →L[ℝ] E)
    (b : P → E) (U : Set P) {p : P} {H C r : ℝ} (hp : p ∈ U)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hsmall : 4 * H * C * r ≤ 1)
    (hDQ : ∀ q ∈ U, (D q).comp (Q q) = ContinuousLinearMap.id ℝ F)
    (hQ : ∀ q ∈ U, ‖Q q‖ ≤ H)
    (hquad : ∀ q ∈ U, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖StripGluing.remainder (f q) (D q) x -
          StripGluing.remainder (f q) (D q) y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hb : ∀ q ∈ U, b q ∈ closedBall (0 : E) r ∧ b q ∈ (Q q).range ∧ f q (b q) = 0)
    (hf : ContinuousWithinAt (fun q ↦ f q (b p)) U p)
    (hD : ContinuousWithinAt (fun q ↦ D q (b p)) U p)
    (hQc : ∀ y : F, ContinuousWithinAt (fun q ↦ Q q y) U p) :
    ContinuousWithinAt b U p := by
  have hfix q (hq : q ∈ U) : StripGluing.picardMap (f q) (D q) (Q q) (b q) = b q :=
    Floer.V5.NativeGluing.picardMap_eq_of_zero_in_range (f q) (D q) (Q q)
      (hDQ q hq) (hb q hq).2.1 (hb q hq).2.2
  have hpic : ContinuousWithinAt
      (fun q ↦ StripGluing.picardMap (f q) (D q) (Q q) (b p)) U p := by
    have heq q : f q 0 + StripGluing.remainder (f q) (D q) (b p) =
        f q (b p) - D q (b p) := by
      unfold StripGluing.remainder
      abel
    simp only [StripGluing.picardMap, heq]
    exact (continuousWithinAt_apply_pointwise Q (fun q ↦ f q (b p) - D q (b p))
      U hQ (hQc _) (hf.sub hD)).neg
  have herr : Tendsto (fun q ↦ 2 *
      ‖StripGluing.picardMap (f q) (D q) (Q q) (b p) - b p‖) (𝓝[U] p) (𝓝 0) := by
    simpa only [hfix p hp, sub_self, norm_zero, mul_zero] using
      (hpic.sub_const (b p)).norm.const_mul 2
  change Tendsto b (𝓝[U] p) (𝓝 (b p))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr
  filter_upwards [self_mem_nhdsWithin] with q hq
  simpa only [hfix p hp] using
    Floer.V5.NativeGluing.norm_sub_le_twice_picard_error hH hC (hQ q hq) hsmall
      (hquad q hq) (hb q hq).1 (hb p hp).1 (hfix q hq) (hfix p hp)

private theorem exists_sliceZeroHomeomorph_pointwise [CompleteSpace E]
    (f : P → E → F) (D : P → E →L[ℝ] F) (Q : P → F →L[ℝ] E)
    (U : Set P) {H C r : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hsmall : 4 * H * C * r ≤ 1)
    (hDQ : ∀ p ∈ U, (D p).comp (Q p) = ContinuousLinearMap.id ℝ F)
    (hQ : ∀ p ∈ U, ‖Q p‖ ≤ H)
    (hquad : ∀ p ∈ U, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖StripGluing.remainder (f p) (D p) x -
          StripGluing.remainder (f p) (D p) y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hdefect : ∀ p ∈ U, H * ‖f p 0‖ ≤ r / 2)
    (hf : ∀ x ∈ closedBall (0 : E) r, ContinuousOn (fun p ↦ f p x) U)
    (hDc : ∀ x ∈ closedBall (0 : E) r, ContinuousOn (fun p ↦ D p x) U)
    (hQc : ∀ y : F, ContinuousOn (fun p ↦ Q p y) U) :
    ∃ e : U ≃ₜ Gluing.SliceZeros f Q U r,
      ∀ p : U, (e p).val.1 = p.val ∧ ‖(e p).val.2‖ ≤ 2 * H * ‖f p.val 0‖ := by
  classical
  have hex p (hp : p ∈ U) := StripGluing.exists_unique_zero_in_slice
    (f p) (D p) (Q p) hH hC hr (hDQ p hp) (hQ p hp) (hquad p hp)
      hsmall (hdefect p hp)
  let b : P → E := fun p ↦ if hp : p ∈ U then (hex p hp).choose else 0
  have hb p (hp : p ∈ U) := (hex p hp).choose_spec
  have hzero p (hp : p ∈ U) :
      b p ∈ closedBall (0 : E) r ∧ b p ∈ (Q p).range ∧ f p (b p) = 0 := by
    simpa only [b, dite_eq_left hp] using
      show (hex p hp).choose ∈ closedBall (0 : E) r ∧
        (hex p hp).choose ∈ (Q p).range ∧ f p (hex p hp).choose = 0 from
        ⟨(hb p hp).1, (hb p hp).2.1, (hb p hp).2.2.1⟩
  have hbc : ContinuousOn b U := by
    intro p hp
    exact continuousWithinAt_slice_zeros_pointwise f D Q b U hp hH hC hsmall hDQ hQ
      hquad hzero (hf _ (hzero p hp).1 p hp) (hDc _ (hzero p hp).1 p hp)
      (fun y ↦ hQc y p hp)
  let e := Gluing.sliceZeroHomeomorph f Q U r b hbc hzero (by
    intro p hp x hx hxs hfx
    simpa only [b, dite_eq_left hp] using (hb p hp).2.2.2.2.1 x hx hxs hfx)
  refine ⟨e, fun p ↦ ⟨rfl, ?_⟩⟩
  change ‖b p.val‖ ≤ _
  simpa only [b, dite_eq_left p.property] using (hb p.val p.property).2.2.2.1

end Analytic

private def neckHomeomorph (R₀ : ℝ) : Ioo (0 : ℝ) (Real.exp (-R₀)) ≃ₜ Ioi R₀ where
  toFun a := ⟨-Real.log a.val, by
    change R₀ < -Real.log a.val
    have h := Real.log_lt_log a.property.1 a.property.2
    rw [Real.log_exp] at h
    linarith⟩
  invFun R := ⟨Real.exp (-R.val), Real.exp_pos _, Real.exp_lt_exp.2
    (neg_lt_neg (show R₀ < R.val from R.property))⟩
  left_inv a := Subtype.ext (by simp [Real.exp_log a.property.1])
  right_inv R := Subtype.ext (by simp)
  continuous_toFun := (Continuous.neg (continuous_subtype_val.log (fun a ↦
    ne_of_gt a.property.1))).subtype_mk _
  continuous_invFun := (Real.continuous_exp.comp continuous_subtype_val.neg).subtype_mk _

private theorem neckHomeomorph_tendsto (R₀ : ℝ)
    (a : ℕ → Ioo (0 : ℝ) (Real.exp (-R₀))) :
    Tendsto (fun k ↦ (a k).val) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ (neckHomeomorph R₀ (a k)).val) atTop atTop := by
  have heq : (fun k ↦ (a k).val) =
      fun k ↦ Real.exp (-(neckHomeomorph R₀ (a k)).val) := by
    funext k
    simp [neckHomeomorph, Real.exp_log (a k).property.1]
  rw [heq, Real.tendsto_exp_comp_nhds_zero, tendsto_neg_atBot_iff]

section Acceptance

variable {E F : Type*} {S Building Class : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace S]

private theorem endGluingAcceptance_of_pointwise_data
    (converges : (ℕ → S) → Building → Prop) (classOf : S → Class)
    (totalClass : Building → Class) (b : Building)
    (f : ℝ → E → F) (D : ℝ → E →L[ℝ] F) (Q : ℝ → F →L[ℝ] E)
    (R₀ H C r : ℝ) (U : Set S)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hr : 0 ≤ r) (hsmall : 4 * H * C * r ≤ 1)
    (hDQ : ∀ R ∈ Ioi R₀, (D R).comp (Q R) = ContinuousLinearMap.id ℝ F)
    (hQ : ∀ R ∈ Ioi R₀, ‖Q R‖ ≤ H)
    (hquad : ∀ R ∈ Ioi R₀, ∀ x ∈ closedBall (0 : E) r,
      ∀ y ∈ closedBall (0 : E) r,
        ‖StripGluing.remainder (f R) (D R) x -
            StripGluing.remainder (f R) (D R) y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hdefect : ∀ R ∈ Ioi R₀, H * ‖f R 0‖ ≤ r / 2)
    (hf : ∀ x ∈ closedBall (0 : E) r, ContinuousOn (fun R ↦ f R x) (Ioi R₀))
    (hDc : ∀ x ∈ closedBall (0 : E) r, ContinuousOn (fun R ↦ D R x) (Ioi R₀))
    (hQc : ∀ y : F, ContinuousOn (fun R ↦ Q R y) (Ioi R₀))
    (repr : ℝ × E → S) (read : S → ℝ)
    (hrepr : ContinuousOn repr (Ioi R₀ ×ˢ closedBall (0 : E) r))
    (hread : ContinuousOn read U)
    (hinto : ∀ R ∈ Ioi R₀, ∀ x ∈ closedBall (0 : E) r,
      x ∈ (Q R).range → f R x = 0 → repr (R, x) ∈ U)
    (hgauge : ∀ R ∈ Ioi R₀, ∀ x ∈ closedBall (0 : E) r,
      x ∈ (Q R).range → f R x = 0 → read (repr (R, x)) = R)
    (hrecover : ∀ z ∈ U, read z ∈ Ioi R₀ ∧ ∃ x ∈ closedBall (0 : E) r,
      x ∈ (Q (read z)).range ∧ f (read z) x = 0 ∧ repr (read z, x) = z)
    (hclass : ∀ R ∈ Ioi R₀, ∀ x ∈ closedBall (0 : E) r,
      x ∈ (Q R).range → f R x = 0 → classOf (repr (R, x)) = totalClass b)
    (hopen : IsOpen U)
    (htrace : ∀ u, converges u b → ∀ᶠ k in atTop, u k ∈ U)
    (hneck : ∀ u : ℕ → U,
      Tendsto (fun k ↦ read (u k).val) atTop atTop ↔ converges (fun k ↦ (u k).val) b) :
    NativeInterface.EndGluingAcceptance converges classOf totalClass b := by
  obtain ⟨e, he⟩ := exists_sliceZeroHomeomorph_pointwise f D Q (Ioi R₀)
    hH hC hr hsmall hDQ hQ hquad hdefect hf hDc hQc
  let g := Gluing.recoveredModuliHomeomorph f Q (Ioi R₀) U r e (fun p ↦ (he p).1)
    repr read hrepr hread hinto hgauge hrecover
  have hg (R : Ioi R₀) : read (g R).val = R.val := by
    change read (repr (e R).val) = R.val
    exact (hgauge _ (e R).property.1 _ (e R).property.2.1
      (e R).property.2.2.1 (e R).property.2.2.2).trans (he R).1
  let collar := (neckHomeomorph R₀).trans g
  refine ⟨Real.exp (-R₀), U, Real.exp_pos _, hopen, htrace, collar, ?_, ?_⟩
  · intro a
    exact hclass _ (e (neckHomeomorph R₀ a)).property.1 _
      (e (neckHomeomorph R₀ a)).property.2.1
      (e (neckHomeomorph R₀ a)).property.2.2.1
      (e (neckHomeomorph R₀ a)).property.2.2.2
  · intro a
    refine (neckHomeomorph_tendsto R₀ a).trans ?_
    have heq : (fun k ↦ (neckHomeomorph R₀ (a k)).val) =
        fun k ↦ read (collar (a k)).val := by
      funext k
      exact (hg (neckHomeomorph R₀ (a k))).symm
    rw [heq]
    exact hneck (fun k ↦ collar (a k))

end Acceptance

section Block

open Slice.Block

variable {t : ℝ} {input output : Chord t}

/-- The actual translation class, with the frozen interface as its return type.
This adapter avoids identifying the older opaque quotient alias in public signatures. -/
def stripModuliPoint (u : {u : NativeInterface.Strip input output // u.Nonstationary}) :
    NativeInterface.StripModuli input output := Floer.stripGluingModuliPoint u

/-- The fixed geometric breaking relation on the actual block translation quotient.
It uses the existing smooth convergence, separated shifts, energy conservation and
integral class conservation, rather than a relation defined by a gluing image. -/
def TwoLevelConvergence (u : ℕ → NativeInterface.StripModuli input output)
    (b : Floer.BrokenStrip input output) : Prop :=
  ∃ v : ℕ → {v : NativeInterface.Strip input output // v.Nonstationary},
    (∀ k, stripModuliPoint (v k) = u k) ∧
      Floer.StripConvergesWithoutBubbles (fun k ↦ (v k).val) b

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (NativeInterface.StripModuli input output)]

/-- Conditional U1/U2 assembly in the frozen acceptance proposition for native block
strips. The analytic correction is constructed and is continuous under pointwise
operator continuity. All geometric splice, representation, recovery, gauge, topology,
class-addition and neck-convergence premises remain explicit. The class group is the
actual integral labelled mapping-cone group; no Maslov quotient is used. -/
theorem twoLevel_endGluingAcceptance_of_pointwise
    (b : Floer.BrokenStrip input output)
    (classOf : NativeInterface.StripModuli input output →
      ↥(PolygonClass (TopCat.of (Fin 3 → UnitSphere))
        (Floer.stripLabels (TiltedTorus.vertexTorus t) trine)))
    (hclassOf : ∀ v : {v : NativeInterface.Strip input output // v.Nonstationary},
      classOf (stripModuliPoint v) = v.val.polygonClass)
    (f : ℝ → E → F) (D : ℝ → E →L[ℝ] F) (Q : ℝ → F →L[ℝ] E)
    (R₀ H C r : ℝ) (U : Set (NativeInterface.StripModuli input output))
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hr : 0 ≤ r) (hsmall : 4 * H * C * r ≤ 1)
    (hDQ : ∀ R ∈ Ioi R₀, (D R).comp (Q R) = ContinuousLinearMap.id ℝ F)
    (hQ : ∀ R ∈ Ioi R₀, ‖Q R‖ ≤ H)
    (hquad : ∀ R ∈ Ioi R₀, ∀ x ∈ closedBall (0 : E) r,
      ∀ y ∈ closedBall (0 : E) r,
        ‖StripGluing.remainder (f R) (D R) x -
            StripGluing.remainder (f R) (D R) y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hdefect : ∀ R ∈ Ioi R₀, H * ‖f R 0‖ ≤ r / 2)
    (hf : ∀ x ∈ closedBall (0 : E) r, ContinuousOn (fun R ↦ f R x) (Ioi R₀))
    (hDc : ∀ x ∈ closedBall (0 : E) r, ContinuousOn (fun R ↦ D R x) (Ioi R₀))
    (hQc : ∀ y : F, ContinuousOn (fun R ↦ Q R y) (Ioi R₀))
    (repr : ℝ × E → NativeInterface.StripModuli input output)
    (read : NativeInterface.StripModuli input output → ℝ)
    (hrepr : ContinuousOn repr (Ioi R₀ ×ˢ closedBall (0 : E) r))
    (hread : ContinuousOn read U)
    (hinto : ∀ R ∈ Ioi R₀, ∀ x ∈ closedBall (0 : E) r,
      x ∈ (Q R).range → f R x = 0 → repr (R, x) ∈ U)
    (hgauge : ∀ R ∈ Ioi R₀, ∀ x ∈ closedBall (0 : E) r,
      x ∈ (Q R).range → f R x = 0 → read (repr (R, x)) = R)
    (hrecover : ∀ z ∈ U, read z ∈ Ioi R₀ ∧ ∃ x ∈ closedBall (0 : E) r,
      x ∈ (Q (read z)).range ∧ f (read z) x = 0 ∧ repr (read z, x) = z)
    (hclass : ∀ R ∈ Ioi R₀, ∀ x ∈ closedBall (0 : E) r,
      x ∈ (Q R).range → f R x = 0 →
        ∃ v : {v : NativeInterface.Strip input output // v.Nonstationary},
          stripModuliPoint v = repr (R, x) ∧ v.val.polygonClass = b.polygonClass)
    (hopen : IsOpen U)
    (htrace : ∀ u, TwoLevelConvergence u b → ∀ᶠ k in atTop, u k ∈ U)
    (hneck : ∀ u : ℕ → U,
      Tendsto (fun k ↦ read (u k).val) atTop atTop ↔
        TwoLevelConvergence (fun k ↦ (u k).val) b) :
    NativeInterface.EndGluingAcceptance TwoLevelConvergence classOf
      Floer.BrokenStrip.polygonClass b := by
  apply endGluingAcceptance_of_pointwise_data TwoLevelConvergence classOf
    Floer.BrokenStrip.polygonClass b f D Q R₀ H C r U hH hC hr hsmall hDQ hQ hquad
      hdefect hf hDc hQc repr read hrepr hread hinto hgauge hrecover _ hopen htrace hneck
  intro R hR x hx hxs hfx
  obtain ⟨v, hv, hvclass⟩ := hclass R hR x hx hxs hfx
  rw [← hv, hclassOf]
  exact hvclass

end Block

section Bubble

open Slice.Block

variable {t : ℝ} (p : Corner t)

local notation "corner" => Gluing.constantChord (L₀ := TiltedTorus.vertexTorus t)
  (L₁ := trine) stripData stripData_hamiltonian p
local notation "S" => NativeInterface.StripModuli corner corner
local notation "B" => NativeInterface.ConstantStripBubble stripData stripData_hamiltonian p
  (Floer.V4.potentialProductStructure (Fin 3)) (lowerMaslov t) upperMaslov

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Conditional U4/U5 assembly for precisely the nine nodal configurations counted
by `card_constantStripBubble`. The conclusion is the frozen acceptance proposition.
The common product structure, actual stationary main strip and both labelled disc
fibres are fixed. Boundary plumbing, ghost stabilization, native equation realization,
evaluation regularity, inverse gluing, and the Gromov topology are not supplied here. -/
theorem constantStripBubbleGluingAcceptance_of_pointwise
    [TopologicalSpace S]
    (converges : (ℕ → S) → B → Prop) (classOf : S → StripRelativeClass t)
    (hclassOf : ∀ v : {v : NativeInterface.Strip corner corner // v.Nonstationary},
      classOf (stripModuliPoint v) = v.val.polygonClass)
    (f : B → ℝ → E → F) (D : B → ℝ → E →L[ℝ] F) (Q : B → ℝ → F →L[ℝ] E)
    (R₀ H C r : B → ℝ) (U : B → Set S)
    (hH : ∀ b, 0 ≤ H b) (hC : ∀ b, 0 ≤ C b) (hr : ∀ b, 0 ≤ r b)
    (hsmall : ∀ b, 4 * H b * C b * r b ≤ 1)
    (hDQ : ∀ b R, R ∈ Ioi (R₀ b) →
      (D b R).comp (Q b R) = ContinuousLinearMap.id ℝ F)
    (hQ : ∀ b R, R ∈ Ioi (R₀ b) → ‖Q b R‖ ≤ H b)
    (hquad : ∀ b R, R ∈ Ioi (R₀ b) → ∀ x ∈ closedBall (0 : E) (r b),
      ∀ y ∈ closedBall (0 : E) (r b),
        ‖StripGluing.remainder (f b R) (D b R) x -
            StripGluing.remainder (f b R) (D b R) y‖ ≤ C b * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hdefect : ∀ b R, R ∈ Ioi (R₀ b) → H b * ‖f b R 0‖ ≤ r b / 2)
    (hf : ∀ b x, x ∈ closedBall (0 : E) (r b) →
      ContinuousOn (fun R ↦ f b R x) (Ioi (R₀ b)))
    (hDc : ∀ b x, x ∈ closedBall (0 : E) (r b) →
      ContinuousOn (fun R ↦ D b R x) (Ioi (R₀ b)))
    (hQc : ∀ b y, ContinuousOn (fun R ↦ Q b R y) (Ioi (R₀ b)))
    (repr : B → ℝ × E → S) (read : B → S → ℝ)
    (hrepr : ∀ b, ContinuousOn (repr b) (Ioi (R₀ b) ×ˢ closedBall (0 : E) (r b)))
    (hread : ∀ b, ContinuousOn (read b) (U b))
    (hinto : ∀ b R, R ∈ Ioi (R₀ b) → ∀ x ∈ closedBall (0 : E) (r b),
      x ∈ (Q b R).range → f b R x = 0 → repr b (R, x) ∈ U b)
    (hgauge : ∀ b R, R ∈ Ioi (R₀ b) → ∀ x ∈ closedBall (0 : E) (r b),
      x ∈ (Q b R).range → f b R x = 0 → read b (repr b (R, x)) = R)
    (hrecover : ∀ b z, z ∈ U b → read b z ∈ Ioi (R₀ b) ∧
      ∃ x ∈ closedBall (0 : E) (r b), x ∈ (Q b (read b z)).range ∧
        f b (read b z) x = 0 ∧ repr b (read b z, x) = z)
    (hclass : ∀ b R, R ∈ Ioi (R₀ b) → ∀ x ∈ closedBall (0 : E) (r b),
      x ∈ (Q b R).range → f b R x = 0 →
        ∃ v : {v : NativeInterface.Strip corner corner // v.Nonstationary},
          stripModuliPoint v = repr b (R, x) ∧
            v.val.polygonClass = constantStripBubbleClass p b)
    (hopen : ∀ b, IsOpen (U b))
    (htrace : ∀ b u, converges u b → ∀ᶠ k in atTop, u k ∈ U b)
    (hneck : ∀ b (u : ℕ → U b),
      Tendsto (fun k ↦ read b (u k).val) atTop atTop ↔
        converges (fun k ↦ (u k).val) b) :
    NativeInterface.ConstantStripBubbleGluingAcceptance stripData stripData_hamiltonian p
      (Floer.V4.potentialProductStructure (Fin 3)) (lowerMaslov t) upperMaslov
        converges classOf (constantStripBubbleClass p) := by
  intro b
  apply endGluingAcceptance_of_pointwise_data converges classOf (constantStripBubbleClass p)
    b (f b) (D b) (Q b) (R₀ b) (H b) (C b) (r b) (U b) (hH b) (hC b) (hr b)
      (hsmall b) (hDQ b) (hQ b) (hquad b) (hdefect b) (hf b) (hDc b) (hQc b)
      (repr b) (read b) (hrepr b) (hread b) (hinto b) (hgauge b) (hrecover b) _
      (hopen b) (htrace b) (hneck b)
  intro R hR x hx hxs hfx
  obtain ⟨v, hv, hvclass⟩ := hclass b R hR x hx hxs hfx
  rw [← hv, hclassOf]
  exact hvclass

end Bubble

end JainFirst.Native.BlockG
