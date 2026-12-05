module

public import JainFirst.Unconditional.StageGluing.Frames.Transport.Compactified

/-!
# The spliced transport of one sphere coordinate

Fixed data: two compactified sphere strips `uu`, `vv` (the straightened fixed strips) with transports
`Tu`, `Tv`, the straightened middle-chord point `c` (end column of `uu` at `+∞` and of `vv` at `-∞`)
and a unit vector `f ⊥ c`. One neck (`SpliceData`): a compactified sphere strip `U` that equals
`uu(· + R)` left of `s = -1` and `vv(· - R)` right of `s = 1`. The spliced matrix is

`T(q) = spliceFrame c f (U(q), Tu(q + R) Euᵀ f, Tv(q - R) Evᵀ f, β(q)) · Π`,
`Π = spherePairRotationMatrix U(½,½) c`.

Off the window it is `Tu(· + R) (Euᵀ Π)` resp. `Tv(· - R) (Evᵀ Π)` exactly. Under the condition `Good`
(the projected blend is not small everywhere, and `U(½,½)` is not antipodal to `c`) it is a
`SphereStripTransport` of `U`, with the tail formulas inherited from `Tu`, `Tv`.
-/

@[expose] public noncomputable section

open Filter Function Matrix Metric Set Topology
open scoped ContDiff Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames.Transport

open JainFirst.Floer JainFirst.Floer.V4
open JainFirst.Native.BlockG2 (lengthShift continuous_lengthShift lengthShift_stripParameter)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R³" => Fin 3 → ℝ
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Q" => ChordInterval × ChordInterval
local notation "mid" => stripTransportMidpoint

/-- The continuous linear map `M ↦ M v`. -/
def mulVecCLM (v : R³) : M₃ →L[ℝ] R³ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M N ↦ Matrix.add_mulVec M N v
      map_smul' := fun a M ↦ Matrix.smul_mulVec a M v }

theorem mulVecCLM_apply (v : R³) (M : M₃) : mulVecCLM v M = M *ᵥ v := rfl

theorem norm_mulVecCLM_le (v : R³) : ‖mulVecCLM v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun M ↦ by
    rw [mulVecCLM_apply, mul_comm]
    exact Matrix.linfty_opNorm_mulVec M v

/-- The fixed data of a splice. -/
structure SpliceFixed {uu vv : C(Q, UnitSphere)} (Tu : SphereStripTransport uu)
    (Tv : SphereStripTransport vv) (c : UnitSphere) (f : R³) : Prop where
  uEnd : ∀ t, uu (chordFinish, t) = c
  vEnd : ∀ t, vv (chordStart, t) = c
  f_unit : f ⬝ᵥ f = 1
  cf : rawPt c ⬝ᵥ f = 0

/-- One neck: a strip equal to the translated fixed strips off the window. -/
structure SpliceData (uu vv : C(Q, UnitSphere)) where
  U : C(Q, UnitSphere)
  R : ℝ
  left : ∀ q : Q, (q.1 : ℝ) ≤ stripParameter (-1) → U q = uu (lengthShift R q.1, q.2)
  right : ∀ q : Q, (stripParameter 1 : ℝ) ≤ q.1 → U q = vv (lengthShift (-R) q.1, q.2)
  smooth : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ rawPt (stripMap U z)) Floer.closedStrip

/-- The left end matrix `Eu`. -/
def endLeft {uu : C(Q, UnitSphere)} (Tu : SphereStripTransport uu) : M₃ :=
  Tu.matrix (chordFinish, mid)

/-- The right end matrix `Ev`. -/
def endRight {vv : C(Q, UnitSphere)} (Tv : SphereStripTransport vv) : M₃ :=
  Tv.matrix (chordStart, mid)

section Ends

variable {uu vv : C(Q, UnitSphere)} {Tu : SphereStripTransport uu} {Tv : SphereStripTransport vv}
  {c : UnitSphere} {f : R³}

theorem endLeft_mem (Tu : SphereStripTransport uu) : endLeft Tu ∈ SO₃ := Tu.orthogonal _

theorem endRight_mem (Tv : SphereStripTransport vv) : endRight Tv ∈ SO₃ := Tv.orthogonal _

theorem endLeft_transpose_mulVec (hF : SpliceFixed Tu Tv c f) :
    (endLeft Tu)ᵀ *ᵥ rawPt c = rawPt (uu (mid, mid)) := by
  have h := Tu.transport (chordFinish, mid)
  rw [hF.uEnd] at h
  change endLeft Tu *ᵥ rawPt (uu (mid, mid)) = rawPt c at h
  rw [← h, Matrix.mulVec_mulVec, transpose_mul_self_of_mem (endLeft_mem Tu), Matrix.one_mulVec]

theorem endRight_transpose_mulVec (hF : SpliceFixed Tu Tv c f) :
    (endRight Tv)ᵀ *ᵥ rawPt c = rawPt (vv (mid, mid)) := by
  have h := Tv.transport (chordStart, mid)
  rw [hF.vEnd] at h
  change endRight Tv *ᵥ rawPt (vv (mid, mid)) = rawPt c at h
  rw [← h, Matrix.mulVec_mulVec, transpose_mul_self_of_mem (endRight_mem Tv), Matrix.one_mulVec]

theorem endLeft_finish (hF : SpliceFixed Tu Tv c f) (t : ChordInterval) :
    Tu.matrix (chordFinish, t) = endLeft Tu :=
  matrix_finish_eq Tu hF.uEnd t

theorem endRight_start (hF : SpliceFixed Tu Tv c f) (t : ChordInterval) :
    Tv.matrix (chordStart, t) = endRight Tv :=
  matrix_start_eq Tv hF.vEnd t

end Ends

namespace SpliceData

variable {uu vv : C(Q, UnitSphere)} (S : SpliceData uu vv) (Tu : SphereStripTransport uu)
  (Tv : SphereStripTransport vv) (c : UnitSphere) (f : R³)

/-- The splice input at a point of the compact square. -/
def input (q : Q) : SpliceInput :=
  (rawPt (S.U q), Tu.matrix (lengthShift S.R q.1, q.2) *ᵥ ((endLeft Tu)ᵀ *ᵥ f),
    Tv.matrix (lengthShift (-S.R) q.1, q.2) *ᵥ ((endRight Tv)ᵀ *ᵥ f), spliceCutoff q.1)

/-- The constant alignment `Π`. -/
def align : M₃ := spherePairRotationMatrix (rawPt (S.U (mid, mid))) (rawPt c)

/-- The spliced matrix. -/
def matrixFun (q : Q) : M₃ := spliceFrame (rawPt c) f (S.input Tu Tv f q) * S.align c

/-- The splice is well defined: the projected blend is not small anywhere and the neck centre is
not antipodal to `c`. -/
def Good : Prop :=
  (∀ q : Q, 1 / 4 ≤ spliceBlend (S.input Tu Tv f q) ⬝ᵥ spliceBlend (S.input Tu Tv f q)) ∧
    (rawPt (S.U (mid, mid)) + rawPt c) ⬝ᵥ (rawPt (S.U (mid, mid)) + rawPt c) ≠ 0

variable {S Tu Tv c f}

theorem input_eq_left (hF : SpliceFixed Tu Tv c f) {q : Q} (hq : (q.1 : ℝ) ≤ stripParameter (-1)) :
    S.input Tu Tv f q =
      ((Tu.matrix (lengthShift S.R q.1, q.2) * (endLeft Tu)ᵀ) *ᵥ rawPt c,
        (Tu.matrix (lengthShift S.R q.1, q.2) * (endLeft Tu)ᵀ) *ᵥ f,
        (S.input Tu Tv f q).2.2.1, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))
  · change rawPt (S.U q) = _
    rw [S.left q hq, ← Matrix.mulVec_mulVec, endLeft_transpose_mulVec hF]
    exact (Tu.transport _).symm
  · change Tu.matrix (lengthShift S.R q.1, q.2) *ᵥ ((endLeft Tu)ᵀ *ᵥ f) = _
    rw [Matrix.mulVec_mulVec]
  · exact spliceCutoff_eq_zero hq

theorem input_eq_right (hF : SpliceFixed Tu Tv c f) {q : Q} (hq : (stripParameter 1 : ℝ) ≤ q.1) :
    S.input Tu Tv f q =
      ((Tv.matrix (lengthShift (-S.R) q.1, q.2) * (endRight Tv)ᵀ) *ᵥ rawPt c,
        (S.input Tu Tv f q).2.1,
        (Tv.matrix (lengthShift (-S.R) q.1, q.2) * (endRight Tv)ᵀ) *ᵥ f, 1) := by
  refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ ?_))
  · change rawPt (S.U q) = _
    rw [S.right q hq, ← Matrix.mulVec_mulVec, endRight_transpose_mulVec hF]
    exact (Tv.transport _).symm
  · change Tv.matrix (lengthShift (-S.R) q.1, q.2) *ᵥ ((endRight Tv)ᵀ *ᵥ f) = _
    rw [Matrix.mulVec_mulVec]
  · exact spliceCutoff_eq_one hq

theorem leftRot_mem (q' : Q) : Tu.matrix q' * (endLeft Tu)ᵀ ∈ SO₃ :=
  Submonoid.mul_mem _ (Tu.orthogonal q') (transpose_mem_of_mem (endLeft_mem Tu))

theorem rightRot_mem (q' : Q) : Tv.matrix q' * (endRight Tv)ᵀ ∈ SO₃ :=
  Submonoid.mul_mem _ (Tv.orthogonal q') (transpose_mem_of_mem (endRight_mem Tv))

/-- Left of the window the spliced matrix is the translated left transport times `Euᵀ Π`. -/
theorem matrixFun_left (hF : SpliceFixed Tu Tv c f) {q : Q}
    (hq : (q.1 : ℝ) ≤ stripParameter (-1)) :
    S.matrixFun Tu Tv c f q =
      Tu.matrix (lengthShift S.R q.1, q.2) * ((endLeft Tu)ᵀ * S.align c) := by
  rw [matrixFun, input_eq_left hF hq, spliceFrame_left (leftRot_mem _) (rawPt_dotProduct_self c)
    hF.f_unit hF.cf, Matrix.mul_assoc]

/-- Right of the window the spliced matrix is the translated right transport times `Evᵀ Π`. -/
theorem matrixFun_right (hF : SpliceFixed Tu Tv c f) {q : Q}
    (hq : (stripParameter 1 : ℝ) ≤ q.1) :
    S.matrixFun Tu Tv c f q =
      Tv.matrix (lengthShift (-S.R) q.1, q.2) * ((endRight Tv)ᵀ * S.align c) := by
  rw [matrixFun, input_eq_right hF hq, spliceFrame_right (rightRot_mem _)
    (rawPt_dotProduct_self c) hF.f_unit hF.cf, Matrix.mul_assoc]

theorem blend_left (hF : SpliceFixed Tu Tv c f) {q : Q} (hq : (q.1 : ℝ) ≤ stripParameter (-1)) :
    spliceBlend (S.input Tu Tv f q) ⬝ᵥ spliceBlend (S.input Tu Tv f q) = 1 := by
  rw [input_eq_left hF hq, spliceBlend_left (leftRot_mem _) hF.cf,
    mulVec_dotProduct_mulVec_of_mem (leftRot_mem _), hF.f_unit]

theorem blend_right (hF : SpliceFixed Tu Tv c f) {q : Q} (hq : (stripParameter 1 : ℝ) ≤ q.1) :
    spliceBlend (S.input Tu Tv f q) ⬝ᵥ spliceBlend (S.input Tu Tv f q) = 1 := by
  rw [input_eq_right hF hq, spliceBlend_right (rightRot_mem _) hF.cf,
    mulVec_dotProduct_mulVec_of_mem (rightRot_mem _), hF.f_unit]

variable (S Tu Tv c f)

theorem continuous_input : Continuous (S.input Tu Tv f) := by
  have hshift (a : ℝ) : Continuous (fun q : Q ↦ ((lengthShift a q.1, q.2) : Q)) :=
    (continuous_lengthShift.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd
  have hraw : Continuous (fun q : Q ↦ rawPt (S.U q)) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_subtype_val.comp S.U.continuous)
  exact hraw.prodMk (((Tu.matrix.continuous.comp (hshift _)).matrix_mulVec continuous_const).prodMk
    (((Tv.matrix.continuous.comp (hshift _)).matrix_mulVec continuous_const).prodMk
      (continuous_spliceCutoff.comp continuous_fst)))

/-- The splice input in strip coordinates. -/
def inputStrip (z : ℝ × ℝ) : SpliceInput :=
  (rawPt (stripMap S.U z), stripMap Tu.matrix (z.1 + S.R, z.2) *ᵥ ((endLeft Tu)ᵀ *ᵥ f),
    stripMap Tv.matrix (z.1 - S.R, z.2) *ᵥ ((endRight Tv)ᵀ *ᵥ f), spliceCutoff (stripParameter z.1))

theorem input_strip (z : ℝ × ℝ) :
    S.input Tu Tv f (stripParameter z.1, chordParameter z.2) = S.inputStrip Tu Tv f z := by
  simp only [input, inputStrip, stripMap, lengthShift_stripParameter, sub_eq_add_neg]

theorem contDiffOn_translate {w : C(Q, UnitSphere)} (T : SphereStripTransport w) (a : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ stripMap T.matrix (z.1 + a, z.2)) Floer.closedStrip := by
  have hτ : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (z.1 + a, z.2)) := by fun_prop
  exact T.smooth.comp hτ.contDiffOn (fun z hz ↦ hz)

theorem contDiffOn_inputStrip : ContDiffOn ℝ ∞ (S.inputStrip Tu Tv f) Floer.closedStrip := by
  have hTv : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ stripMap Tv.matrix (z.1 - S.R, z.2))
      Floer.closedStrip := by
    simpa only [sub_eq_add_neg] using contDiffOn_translate Tv (-S.R)
  exact S.smooth.prodMk
    (((mulVecCLM _).contDiff.comp_contDiffOn (contDiffOn_translate Tu S.R)).prodMk
      (((mulVecCLM _).contDiff.comp_contDiffOn hTv).prodMk
        (contDiff_spliceCutoff_strip.comp contDiff_fst).contDiffOn))

variable {S Tu Tv c f}

theorem input_mem_spliceOpen (hG : S.Good Tu Tv c f) (q : Q) :
    S.input Tu Tv f q ∈ spliceOpen :=
  show (1 : ℝ) / 8 < _ from lt_of_lt_of_le (by norm_num) (hG.1 q)

theorem continuous_matrixFun (hG : S.Good Tu Tv c f) :
    Continuous (S.matrixFun Tu Tv c f) :=
  ((contDiffOn_spliceFrame _ _).continuousOn.comp_continuous (S.continuous_input Tu Tv f)
    (input_mem_spliceOpen hG)).mul continuous_const

theorem smooth_matrixFun (hG : S.Good Tu Tv c f) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ S.matrixFun Tu Tv c f (stripParameter z.1, chordParameter z.2))
      Floer.closedStrip := by
  have h := ((contDiffOn_spliceFrame (rawPt c) f).comp (S.contDiffOn_inputStrip Tu Tv f)
    (fun z _ ↦ by rw [← S.input_strip]; exact input_mem_spliceOpen hG _)).mul
      (contDiffOn_const (c := S.align c))
  refine h.congr fun z _ ↦ ?_
  simp only [matrixFun, input_strip, Function.comp_apply]

/-- The tail formulas of the spliced matrix, inherited from those of `Tu` and `Tv`. -/
theorem tailFormula_matrixFun (hF : SpliceFixed Tu Tv c f) (positive : Bool) :
    ∃ (n : ℕ) (p : UnitSphere) (A : M₃) (r : ℝ),
      (if positive then r < 1 else 0 < r) ∧ ∀ q : Q,
        (if positive then r ≤ (q.1 : ℝ) else (q.1 : ℝ) ≤ r) →
        S.matrixFun Tu Tv c f q = sphereTransportMatrix
          (fun j ↦ WithLp.ofLp (S.U (q.1, chordIntervalLerp mid
            (sphereTransportSubdivision n j) q.2) : Vec3)) (n + 1) *
          (spherePairRotationMatrix (WithLp.ofLp (p : Vec3))
            (WithLp.ofLp (S.U (q.1, mid) : Vec3)) * A) := by
  cases positive
  · obtain ⟨n, p, A, r, hr, h⟩ := Tu.tailFormula false
    have hr0 : 0 < r := by simpa using hr
    obtain ⟨r', hr', hth⟩ := exists_left_threshold hr0 S.R
    refine ⟨n, p, A * ((endLeft Tu)ᵀ * S.align c), r', by simpa using hr', fun q hq ↦ ?_⟩
    have hq' : (q.1 : ℝ) ≤ r' := by simpa using hq
    obtain ⟨h1, h2⟩ := hth q.1 hq'
    have hcol : ∀ s : ChordInterval, uu (lengthShift S.R q.1, s) = S.U (q.1, s) :=
      fun s ↦ (S.left (q.1, s) h1).symm
    have hT := h (lengthShift S.R q.1, q.2) (by simpa using h2)
    dsimp only at hT
    rw [matrixFun_left hF h1, hT]
    simp only [hcol, Matrix.mul_assoc]
  · obtain ⟨n, p, A, r, hr, h⟩ := Tv.tailFormula true
    have hr1 : r < 1 := by simpa using hr
    obtain ⟨r', hr', hth⟩ := exists_right_threshold hr1 S.R
    refine ⟨n, p, A * ((endRight Tv)ᵀ * S.align c), r', by simpa using hr', fun q hq ↦ ?_⟩
    have hq' : r' ≤ (q.1 : ℝ) := by simpa using hq
    obtain ⟨h1, h2⟩ := hth q.1 hq'
    have hcol : ∀ s : ChordInterval, vv (lengthShift (-S.R) q.1, s) = S.U (q.1, s) :=
      fun s ↦ (S.right (q.1, s) h1).symm
    have hT := h (lengthShift (-S.R) q.1, q.2) (by simpa using h2)
    dsimp only at hT
    rw [matrixFun_right hF h1, hT]
    simp only [hcol, Matrix.mul_assoc]

/-- **The spliced transport of one sphere coordinate.** -/
def transport (hF : SpliceFixed Tu Tv c f) (hG : S.Good Tu Tv c f) :
    SphereStripTransport S.U where
  matrix := ⟨S.matrixFun Tu Tv c f, continuous_matrixFun hG⟩
  orthogonal q := Submonoid.mul_mem _
    (spliceFrame_mem (rawPt_dotProduct_self c) hF.f_unit hF.cf (rawPt_dotProduct_self (S.U q))
      (ne_of_gt (lt_of_lt_of_le (by norm_num) (hG.1 q))))
    (spherePairRotationMatrix_mem_specialOrthogonal (rawPt_dotProduct_self _) hG.2)
  transport q := by
    change S.matrixFun Tu Tv c f q *ᵥ rawPt (S.U (mid, mid)) = rawPt (S.U q)
    rw [matrixFun, ← Matrix.mulVec_mulVec]
    change spliceFrame (rawPt c) f (S.input Tu Tv f q) *ᵥ
      (spherePairRotationMatrix (rawPt (S.U (mid, mid))) (rawPt c) *ᵥ rawPt (S.U (mid, mid))) = _
    rw [spherePairRotationMatrix_mulVec (rawPt_dotProduct_self _) (rawPt_dotProduct_self c) hG.2,
      spliceFrame_mulVec (rawPt_dotProduct_self c) hF.cf]
    rfl
  smooth := smooth_matrixFun hG
  tailFormula := tailFormula_matrixFun hF

theorem transport_matrix (hF : SpliceFixed Tu Tv c f) (hG : S.Good Tu Tv c f)
    (q : Q) : (S.transport hF hG).matrix q = S.matrixFun Tu Tv c f q := rfl

end SpliceData

end JainFirst.Unconditional.StageGluing.Frames.Transport
