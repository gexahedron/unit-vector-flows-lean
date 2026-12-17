module

public import JainFirst.Unconditional.ContinuationBreakingFrames.RotationFrame
public import JainFirst.Unconditional.ContinuationBreakingFrames.NeckJet
public import JainFirst.Unconditional.StageGluing.Frames.Transport.Derivative
import all JainFirst.Floer.V4.PairExistence.StripProductTransport

/-!
# Spliced straightened transports rotated back by the chord flow (roadmap R2, generic layer)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`),
frame layer (PLAN.txt, obstacle O3, roadmap item R2).

Setting: a compactified sphere-product map `P` (the preglue) whose straightened form `Y` (moved
back by the chord flow) satisfies `rawPt (P q d) = rot d q.2 *ᵥ rawPt (Y q d)` for a smooth field
of rotations `rot d t` (the chord flow of a round height Hamiltonian, `RotationFlow`), and `Y` is,
after the recentring shift `κ`, the translate `a(· + R/2)` left of `s = -1` and `b(· - R/2)`
right of `s = 1` (`NeckSplice`), with two FIXED straightened pieces `a`, `b`.

* `neckSpliceData`: per dart, the template's `SpliceData` (StageGluing/Frames/Transport/Splice) of
  the recentred straightened neck;
* `splicedRotationField`: the `RotationField` of `P` (RotationFrame.lean) with matrices
  `rot d t · T_d(q - κ) · T_d(½ - κ, ½)ᵀ · rot d (½)ᵀ`, `T_d` the spliced transport;
* `splicedRotationField_matrix_left` / `_right` (the RETAINED FRAME, coordinator decision on O3):
  off the window the matrix is the rotated certified transport of the fixed straightened piece
  times a constant rotation (`leftAlign`, `rightAlign`); it is gauge-equivalent to, not equal to,
  the frame of a `RetainedNativeChart` of the piece;
* `exists_splicedRotationField_bound`: ONE constant `C`, depending only on the fixed data
  (`rot`, the two fixed transports, the chord point), with
  `‖D matrices‖ ≤ C · (‖D raw Y‖ + 1)` on the closed strip, for every neck length and every neck
  map satisfying the hypotheses.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Native.BlockG2 (lengthShift lengthShift_start lengthShift_finish
  lengthShift_stripParameter)
open JainFirst.Unconditional.StageGluing.Frames.Transport (SpliceData SpliceFixed rawPt
  rawPt_dotProduct_self exists_unit_orthogonal transpose_mul_self_of_mem mul_transpose_self_of_mem
  transpose_mem_of_mem norm_le_three_of_mem stripParameter_val_le uniqueDiffOn_closedStrip'
  hasFDerivWithinAt_translate exists_matrixFun_fderiv_bound endLeft endRight endLeft_mem
  endRight_mem)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "mid" => stripTransportMidpoint
local notation "S₀" => Floer.closedStrip

/-! ## Elementary facts -/

theorem lengthShift_add (a b : ℝ) (c : ChordInterval) :
    lengthShift a (lengthShift b c) = lengthShift (a + b) c := by
  rcases ContinuationBreakingPreglue.chordInterval_cases c with h | h | ⟨s, rfl⟩
  · rw [h, lengthShift_start, lengthShift_start, lengthShift_start]
  · rw [h, lengthShift_finish, lengthShift_finish, lengthShift_finish]
  · simp only [lengthShift_stripParameter]
    congr 1
    ring

theorem lengthShift_zero (c : ChordInterval) : lengthShift 0 c = c := by
  rcases ContinuationBreakingPreglue.chordInterval_cases c with h | h | ⟨s, rfl⟩
  · rw [h, lengthShift_start]
  · rw [h, lengthShift_finish]
  · rw [lengthShift_stripParameter, add_zero]

/-- A point left of `stripParameter (-1)` shifted by `κ` lies left of `stripParameter (κ - 1)`. -/
theorem lengthShift_le_of_le {c : ChordInterval} (hc : (c : ℝ) ≤ stripParameter (-1)) (κ : ℝ) :
    ((lengthShift κ c : ChordInterval) : ℝ) ≤ stripParameter (κ - 1) := by
  rcases ContinuationBreakingPreglue.chordInterval_cases c with h | h | ⟨s, rfl⟩
  · rw [h, lengthShift_start]
    exact (V4.stripParameter_val_mem_Ioo _).1.le
  · rw [h] at hc
    exact absurd hc (not_le.mpr (V4.stripParameter_val_mem_Ioo (-1)).2)
  · rw [lengthShift_stripParameter]
    exact stripParameter_val_le.2 (by linarith [stripParameter_val_le.1 hc])

/-- A point right of `stripParameter 1` shifted by `κ` lies right of `stripParameter (κ + 1)`. -/
theorem le_lengthShift_of_le {c : ChordInterval} (hc : (stripParameter 1 : ℝ) ≤ c) (κ : ℝ) :
    (stripParameter (κ + 1) : ℝ) ≤ ((lengthShift κ c : ChordInterval) : ℝ) := by
  rcases ContinuationBreakingPreglue.chordInterval_cases c with h | h | ⟨s, rfl⟩
  · rw [h] at hc
    exact absurd hc (not_le.mpr (V4.stripParameter_val_mem_Ioo 1).1)
  · rw [h, lengthShift_finish]
    exact (V4.stripParameter_val_mem_Ioo _).2.le
  · rw [lengthShift_stripParameter]
    exact stripParameter_val_le.2 (by linarith [stripParameter_val_le.1 hc])

theorem stripSphereCoordinate_apply_eq {D : Type} [Fintype D] (u : C(Square, D → UnitSphere)) (d : D)
    (q : Square) : stripSphereCoordinate u d q = u q d := by
  rfl

/-- A fixed unit vector orthogonal to a point of the sphere. -/
def unitOrtho (c : UnitSphere) : R³ :=
  Classical.choose (exists_unit_orthogonal (rawPt_dotProduct_self c))

theorem unitOrtho_spec (c : UnitSphere) :
    unitOrtho c ⬝ᵥ unitOrtho c = 1 ∧ rawPt c ⬝ᵥ unitOrtho c = 0 :=
  Classical.choose_spec (exists_unit_orthogonal (rawPt_dotProduct_self c))

/-- The splice data fixed before the neck length at one sphere coordinate. -/
theorem spliceFixed_of_ends {uu vv : C(Square, UnitSphere)} (Tu : SphereStripTransport uu)
    (Tv : SphereStripTransport vv) {c : UnitSphere} (hu : ∀ t, uu (chordFinish, t) = c)
    (hv : ∀ t, vv (chordStart, t) = c) : SpliceFixed Tu Tv c (unitOrtho c) :=
  ⟨hu, hv, (unitOrtho_spec c).1, (unitOrtho_spec c).2⟩

theorem norm_fderivWithin_pi_le' {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)] {f : Point → ∀ i, X i}
    {z : Point} (hf : ∀ i, DifferentiableWithinAt ℝ (fun w ↦ f w i) S₀ z) (hz : z ∈ S₀)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i, ‖fderivWithin ℝ (fun w ↦ f w i) S₀ z‖ ≤ C) :
    ‖fderivWithin ℝ f S₀ z‖ ≤ C := by
  rw [fderivWithin_pi hf (uniqueDiffOn_closedStrip' z hz)]
  exact ContinuousLinearMap.norm_pi_le_of_le hb hC

/-- A smooth map on a vector space has bounded derivative on a compact set, uniformly. -/
theorem exists_fderiv_bound_of_compact {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G : X → Y} (hG : ContDiff ℝ ∞ G) {Kc : Set X}
    (hKc : IsCompact Kc) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Kc, ‖fderiv ℝ G p‖ ≤ C := by
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn
    ((hG.continuous_fderiv (by simp)).continuousOn)
  exact ⟨max C 0, le_max_right _ _, fun p hp ↦ (hC p hp).trans (le_max_left _ _)⟩

/-! ## The neck splice of a straightened map -/

section Neck

variable {D : Type} [Fintype D]

/-- A straightened neck map `Y` with fixed straightened pieces `a` (left) and `b` (right), neck
length `R` and recentring shift `κ`: left of `κ - 1` it is `a` translated by `R/2 - κ`, right of
`κ + 1` it is `b` translated by `-(R/2) - κ`, and it is smooth in raw coordinates. -/
structure NeckSplice (Y a b : C(Square, (D → UnitSphere))) (R κ : ℝ) : Prop where
  left : ∀ q : Square, (q.1 : ℝ) ≤ stripParameter (κ - 1) →
    Y q = a (lengthShift (R / 2 - κ) q.1, q.2)
  right : ∀ q : Square, (stripParameter (κ + 1) : ℝ) ≤ q.1 →
    Y q = b (lengthShift (-(R / 2) - κ) q.1, q.2)
  smooth : ∀ d, ContDiffOn ℝ ∞ (fun z ↦ rawPt (stripMap Y z d)) S₀

variable {Y a b : C(Square, (D → UnitSphere))} {R κ : ℝ}

/-- The recentred neck coordinate. -/
theorem stripMap_neck_coordinate (d : D) (z : Point) :
    stripMap (stripSphereCoordinate (compactStripShift κ Y) d) z = stripMap Y (z.1 + κ, z.2) d := by
  change stripSphereCoordinate (compactStripShift κ Y) d (stripParameter z.1, chordParameter z.2) = _
  rw [stripSphereCoordinate_apply_eq, ← stripMap_compactStripShift]
  rfl

/-- **The neck data at one dart.** -/
def neckSpliceData (hN : NeckSplice Y a b R κ) (d : D) :
    SpliceData (stripSphereCoordinate a d) (stripSphereCoordinate b d) where
  U := stripSphereCoordinate (compactStripShift κ Y) d
  R := R / 2
  left q hq := by
    rw [stripSphereCoordinate_apply_eq, stripSphereCoordinate_apply_eq, compactStripShift_apply,
      hN.left _ (lengthShift_le_of_le hq κ), lengthShift_add, sub_add_cancel]
  right q hq := by
    have h := le_lengthShift_of_le hq κ
    rw [stripSphereCoordinate_apply_eq, stripSphereCoordinate_apply_eq, compactStripShift_apply,
      hN.right (lengthShift κ q.1, q.2) h, lengthShift_add, sub_add_cancel]
  smooth := by
    have hτ : ContDiff ℝ ∞ (fun z : Point ↦ (z.1 + κ, z.2)) := by fun_prop
    refine ((hN.smooth d).comp hτ.contDiffOn (fun z hz ↦ hz)).congr fun z _ ↦ ?_
    simp only [Function.comp_apply]
    rw [stripMap_neck_coordinate]

theorem neckSpliceData_U (hN : NeckSplice Y a b R κ) (d : D) :
    (neckSpliceData hN d).U = stripSphereCoordinate (compactStripShift κ Y) d := rfl

theorem neckSpliceData_R (hN : NeckSplice Y a b R κ) (d : D) : (neckSpliceData hN d).R = R / 2 :=
  rfl

/-- The window closeness of the template from closeness of the neck map on `|s - κ| ≤ 1`. -/
theorem neckSpliceData_close (hN : NeckSplice Y a b R κ) (d : D) {c : (D → UnitSphere)} {η : ℝ}
    (hclose : ∀ z ∈ S₀, |z.1 - κ| ≤ 1 → dist (stripMap Y z) c ≤ η) :
    ∀ z ∈ S₀, |z.1| ≤ 1 → dist (stripMap (neckSpliceData hN d).U z) (c d) ≤ η := by
  intro z hz hz1
  rw [neckSpliceData_U, stripMap_neck_coordinate]
  have hz' : ((z.1 + κ, z.2) : Point) ∈ S₀ := hz
  exact (dist_le_pi_dist _ _ d).trans (hclose _ hz' (by simpa using hz1))

/-! ## The rotated spliced frame -/

/-- A smooth field of rotations along the strip width, per dart. -/
structure RotationFamily (D : Type) where
  /-- The rotation matrices. -/
  rot : D → ℝ → M₃
  mem : ∀ d t, rot d t ∈ SO₃
  smooth : ∀ d, ContDiff ℝ ∞ (rot d)

variable (ρ : RotationFamily D) {P : C(Square, (D → UnitSphere))}
  {Tu : ∀ d, SphereStripTransport (stripSphereCoordinate a d)}
  {Tv : ∀ d, SphereStripTransport (stripSphereCoordinate b d)} {c : (D → UnitSphere)}

/-- The spliced transport at one dart. -/
def neckTransport (hN : NeckSplice Y a b R κ) (hF : ∀ d, SpliceFixed (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (hG : ∀ d, (neckSpliceData hN d).Good (Tu d) (Tv d) (c d) (unitOrtho (c d))) (d : D) :
    SphereStripTransport (neckSpliceData hN d).U :=
  (neckSpliceData hN d).transport (hF d) (hG d)

/-- The point of the recentred square corresponding to a point of the original square. -/
def backShift (κ : ℝ) (q : Square) : Square := (lengthShift (-κ) q.1, q.2)

theorem continuous_backShift (κ : ℝ) : Continuous (backShift κ) :=
  (JainFirst.Native.BlockG2.continuous_lengthShift.comp
    (continuous_const.prodMk continuous_fst)).prodMk continuous_snd

/-- The constant right factor of the rotated spliced matrix. -/
def splicedConst (hN : NeckSplice Y a b R κ)
    (hF : ∀ d, SpliceFixed (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (hG : ∀ d, (neckSpliceData hN d).Good (Tu d) (Tv d) (c d) (unitOrtho (c d))) (d : D) : M₃ :=
  ((neckTransport hN hF hG d).matrix (backShift κ (mid, mid)))ᵀ * (ρ.rot d (mid : ℝ))ᵀ

theorem splicedConst_mem (hN : NeckSplice Y a b R κ)
    (hF : ∀ d, SpliceFixed (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (hG : ∀ d, (neckSpliceData hN d).Good (Tu d) (Tv d) (c d) (unitOrtho (c d))) (d : D) :
    splicedConst ρ hN hF hG d ∈ SO₃ :=
  Submonoid.mul_mem _ (transpose_mem_of_mem ((neckTransport hN hF hG d).orthogonal _))
    (transpose_mem_of_mem (ρ.mem d _))

/-- The rotated spliced matrix at one dart. -/
def splicedMatrix (hN : NeckSplice Y a b R κ)
    (hF : ∀ d, SpliceFixed (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (hG : ∀ d, (neckSpliceData hN d).Good (Tu d) (Tv d) (c d) (unitOrtho (c d))) (d : D) :
    C(Square, M₃) :=
  ⟨fun q ↦ ρ.rot d (q.2 : ℝ) * (neckTransport hN hF hG d).matrix (backShift κ q) *
      splicedConst ρ hN hF hG d,
    ((((ρ.smooth d).continuous.comp (continuous_subtype_val.comp continuous_snd)).mul
      ((neckTransport hN hF hG d).matrix.continuous.comp (continuous_backShift κ))).mul
        continuous_const)⟩

theorem splicedMatrix_apply (hN : NeckSplice Y a b R κ)
    (hF : ∀ d, SpliceFixed (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (hG : ∀ d, (neckSpliceData hN d).Good (Tu d) (Tv d) (c d) (unitOrtho (c d))) (d : D)
    (q : Square) :
    splicedMatrix ρ hN hF hG d q = ρ.rot d (q.2 : ℝ) *
      (neckTransport hN hF hG d).matrix (backShift κ q) * splicedConst ρ hN hF hG d := rfl

/-- In strip coordinates the rotated spliced matrix is the rotation times the translated spliced
transport times the constant factor. -/
theorem splicedMatrix_strip (hN : NeckSplice Y a b R κ)
    (hF : ∀ d, SpliceFixed (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (hG : ∀ d, (neckSpliceData hN d).Good (Tu d) (Tv d) (c d) (unitOrtho (c d))) (d : D)
    {z : Point} (hz : z ∈ S₀) :
    splicedMatrix ρ hN hF hG d (stripParameter z.1, chordParameter z.2) =
      ρ.rot d z.2 * stripMap (neckTransport hN hF hG d).matrix (z.1 + -κ, z.2) *
        splicedConst ρ hN hF hG d := by
  have ht : ((chordParameter z.2 : ChordInterval) : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  rw [splicedMatrix_apply, ht]
  congr 2
  change (neckTransport hN hF hG d).matrix (lengthShift (-κ) (stripParameter z.1), chordParameter z.2) =
    (neckTransport hN hF hG d).matrix (stripParameter (z.1 + -κ), chordParameter z.2)
  rw [lengthShift_stripParameter]

theorem backShift_neck (q : Square) :
    compactStripShift κ Y (backShift κ q) = Y q := by
  rw [compactStripShift_apply]
  change Y (lengthShift κ (lengthShift (-κ) q.1), q.2) = Y q
  rw [lengthShift_add, add_neg_cancel, lengthShift_zero]

/-- **The rotation field of the preglue.** If the preglue `P` is the straightened neck `Y` rotated
by `ρ` (`rawPt (P q d) = rot d q.2 *ᵥ rawPt (Y q d)`), the rotated spliced transports form a
`RotationField` of `P`. -/
def splicedRotationField (hN : NeckSplice Y a b R κ)
    (hF : ∀ d, SpliceFixed (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (hG : ∀ d, (neckSpliceData hN d).Good (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (hP : ∀ q d, rawPt (P q d) = ρ.rot d (q.2 : ℝ) *ᵥ rawPt (Y q d)) : RotationField P where
  matrix := splicedMatrix ρ hN hF hG
  orthogonal d q := Submonoid.mul_mem _
    (Submonoid.mul_mem _ (ρ.mem d _) ((neckTransport hN hF hG d).orthogonal _))
    (splicedConst_mem ρ hN hF hG d)
  transport d q := by
    let T := neckTransport hN hF hG d
    have hU (q' : Square) : rawPt ((neckSpliceData hN d).U q') =
        rawPt (compactStripShift κ Y q' d) := by
      rw [neckSpliceData_U, stripSphereCoordinate_apply_eq]
    have hUbs (q' : Square) : rawPt ((neckSpliceData hN d).U (backShift κ q')) = rawPt (Y q' d) := by
      rw [hU, backShift_neck]
    have hTm : T.matrix (backShift κ (mid, mid)) *ᵥ rawPt ((neckSpliceData hN d).U (mid, mid)) =
        rawPt (Y (mid, mid) d) := by
      rw [← hUbs]
      exact T.transport _
    have hTq : T.matrix (backShift κ q) *ᵥ rawPt ((neckSpliceData hN d).U (mid, mid)) =
        rawPt (Y q d) := by
      rw [← hUbs]
      exact T.transport _
    have hinv : (T.matrix (backShift κ (mid, mid)))ᵀ *ᵥ rawPt (Y (mid, mid) d) =
        rawPt ((neckSpliceData hN d).U (mid, mid)) := by
      rw [← hTm, Matrix.mulVec_mulVec, transpose_mul_self_of_mem (T.orthogonal _),
        Matrix.one_mulVec]
    have hrr (x : R³) : (ρ.rot d (mid : ℝ))ᵀ *ᵥ (ρ.rot d (mid : ℝ) *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, transpose_mul_self_of_mem (ρ.mem d _), Matrix.one_mulVec]
    have hPm : rawPt (P (mid, mid) d) = ρ.rot d (mid : ℝ) *ᵥ rawPt (Y (mid, mid) d) :=
      hP (mid, mid) d
    change splicedMatrix ρ hN hF hG d q *ᵥ rawPt (P (mid, mid) d) = rawPt (P q d)
    rw [splicedMatrix_apply, hPm, hP q d, splicedConst]
    simp only [← Matrix.mulVec_mulVec, hrr]
    change ρ.rot d (q.2 : ℝ) *ᵥ T.matrix (backShift κ q) *ᵥ
      (T.matrix (backShift κ (mid, mid)))ᵀ *ᵥ rawPt (Y (mid, mid) d) = _
    rw [hinv, hTq]
  smooth d := by
    let T := neckTransport hN hF hG d
    have h := (((ρ.smooth d).comp contDiff_snd).contDiffOn.mul
      (JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.contDiffOn_translate T (-κ))).mul
        (contDiffOn_const (c := splicedConst ρ hN hF hG d))
    exact h.congr fun z hz ↦ splicedMatrix_strip ρ hN hF hG d hz

theorem splicedRotationField_matrix (hN : NeckSplice Y a b R κ)
    (hF : ∀ d, SpliceFixed (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (hG : ∀ d, (neckSpliceData hN d).Good (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (hP : ∀ q d, rawPt (P q d) = ρ.rot d (q.2 : ℝ) *ᵥ rawPt (Y q d)) (d : D) :
    (splicedRotationField ρ hN hF hG hP).matrix d = splicedMatrix ρ hN hF hG d := rfl

/-- The constant left alignment: off the window to the left the retained matrix is
`rot · Tu(translated) · leftAlign`. -/
def leftAlign (hN : NeckSplice Y a b R κ)
    (hF : ∀ d, SpliceFixed (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (hG : ∀ d, (neckSpliceData hN d).Good (Tu d) (Tv d) (c d) (unitOrtho (c d))) (d : D) : M₃ :=
  (endLeft (Tu d))ᵀ * (neckSpliceData hN d).align (c d) * splicedConst ρ hN hF hG d

/-- The constant right alignment: off the window to the right the retained matrix is
`rot · Tv(translated) · rightAlign`. -/
def rightAlign (hN : NeckSplice Y a b R κ)
    (hF : ∀ d, SpliceFixed (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (hG : ∀ d, (neckSpliceData hN d).Good (Tu d) (Tv d) (c d) (unitOrtho (c d))) (d : D) : M₃ :=
  (endRight (Tv d))ᵀ * (neckSpliceData hN d).align (c d) * splicedConst ρ hN hF hG d

theorem leftAlign_mem (hN : NeckSplice Y a b R κ)
    (hF : ∀ d, SpliceFixed (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (hG : ∀ d, (neckSpliceData hN d).Good (Tu d) (Tv d) (c d) (unitOrtho (c d))) (d : D) :
    leftAlign ρ hN hF hG d ∈ SO₃ :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ (transpose_mem_of_mem (endLeft_mem _))
    (spherePairRotationMatrix_mem_specialOrthogonal (rawPt_dotProduct_self _) (hG d).2))
    (splicedConst_mem ρ hN hF hG d)

theorem rightAlign_mem (hN : NeckSplice Y a b R κ)
    (hF : ∀ d, SpliceFixed (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (hG : ∀ d, (neckSpliceData hN d).Good (Tu d) (Tv d) (c d) (unitOrtho (c d))) (d : D) :
    rightAlign ρ hN hF hG d ∈ SO₃ :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ (transpose_mem_of_mem (endRight_mem _))
    (spherePairRotationMatrix_mem_specialOrthogonal (rawPt_dotProduct_self _) (hG d).2))
    (splicedConst_mem ρ hN hF hG d)

/-- **The retained frame left of the window.** For `s ≤ κ - 1` the retained matrix is the rotated
certified transport `Tu` of the fixed straightened left piece, translated by `R/2 - κ`, times the
constant rotation `leftAlign`. -/
theorem splicedRotationField_matrix_left (hN : NeckSplice Y a b R κ)
    (hF : ∀ d, SpliceFixed (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (hG : ∀ d, (neckSpliceData hN d).Good (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (hP : ∀ q d, rawPt (P q d) = ρ.rot d (q.2 : ℝ) *ᵥ rawPt (Y q d)) (d : D)
    {z : Point} (hz : z ∈ S₀) (hzl : z.1 ≤ κ - 1) :
    (splicedRotationField ρ hN hF hG hP).matrix d (stripParameter z.1, chordParameter z.2) =
      ρ.rot d z.2 * stripMap (Tu d).matrix (z.1 + (R / 2 - κ), z.2) * leftAlign ρ hN hF hG d := by
  rw [splicedRotationField_matrix, splicedMatrix_strip ρ hN hF hG d hz]
  have hq : ((stripParameter (z.1 + -κ) : ChordInterval) : ℝ) ≤ stripParameter (-1) :=
    stripParameter_val_le.2 (by linarith)
  have h := SpliceData.matrixFun_left (S := neckSpliceData hN d) (hF d)
    (q := (stripParameter (z.1 + -κ), chordParameter z.2)) hq
  have hT : stripMap (neckTransport hN hF hG d).matrix (z.1 + -κ, z.2) =
      (neckSpliceData hN d).matrixFun (Tu d) (Tv d) (c d) (unitOrtho (c d))
        (stripParameter (z.1 + -κ), chordParameter z.2) := rfl
  rw [hT, h, neckSpliceData_R, lengthShift_stripParameter, leftAlign]
  have he : z.1 + -κ + R / 2 = z.1 + (R / 2 - κ) := by ring
  rw [he]
  change _ = ρ.rot d z.2 * (Tu d).matrix (stripParameter (z.1 + (R / 2 - κ)), chordParameter z.2) * _
  simp only [Matrix.mul_assoc]

/-- **The retained frame right of the window.** For `s ≥ κ + 1` the retained matrix is the rotated
certified transport `Tv` of the fixed straightened right piece, translated by `-(R/2) - κ`, times
the constant rotation `rightAlign`. -/
theorem splicedRotationField_matrix_right (hN : NeckSplice Y a b R κ)
    (hF : ∀ d, SpliceFixed (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (hG : ∀ d, (neckSpliceData hN d).Good (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (hP : ∀ q d, rawPt (P q d) = ρ.rot d (q.2 : ℝ) *ᵥ rawPt (Y q d)) (d : D)
    {z : Point} (hz : z ∈ S₀) (hzr : κ + 1 ≤ z.1) :
    (splicedRotationField ρ hN hF hG hP).matrix d (stripParameter z.1, chordParameter z.2) =
      ρ.rot d z.2 * stripMap (Tv d).matrix (z.1 + (-(R / 2) - κ), z.2) *
        rightAlign ρ hN hF hG d := by
  rw [splicedRotationField_matrix, splicedMatrix_strip ρ hN hF hG d hz]
  have hq : (stripParameter 1 : ℝ) ≤ ((stripParameter (z.1 + -κ) : ChordInterval) : ℝ) :=
    stripParameter_val_le.2 (by linarith)
  have h := SpliceData.matrixFun_right (S := neckSpliceData hN d) (hF d)
    (q := (stripParameter (z.1 + -κ), chordParameter z.2)) hq
  have hT : stripMap (neckTransport hN hF hG d).matrix (z.1 + -κ, z.2) =
      (neckSpliceData hN d).matrixFun (Tu d) (Tv d) (c d) (unitOrtho (c d))
        (stripParameter (z.1 + -κ), chordParameter z.2) := rfl
  rw [hT, h, neckSpliceData_R, lengthShift_stripParameter, rightAlign]
  have he : z.1 + -κ + -(R / 2) = z.1 + (-(R / 2) - κ) := by ring
  rw [he]
  change _ = ρ.rot d z.2 * (Tv d).matrix (stripParameter (z.1 + (-(R / 2) - κ)), chordParameter z.2) * _
  simp only [Matrix.mul_assoc]

/-! ## The uniform derivative bound -/

/-- **Uniform derivative bound of the rotated spliced frame.** One constant `C ≥ 0`, depending only
on the rotation family, the two fixed transports and the chord point, such that for EVERY neck
map, neck length and recentring shift satisfying the hypotheses, the strip derivative of the
retained rotation matrices is at most `C · (B + 1)` where `B` bounds the raw derivative of the
straightened neck map at that point. -/
theorem exists_splicedRotationField_bound
    (hTu : ∀ d, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap (Tu d).matrix) S₀ z‖ ≤ C)
    (hTv : ∀ d, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap (Tv d).matrix) S₀ z‖ ≤ C)
    (hF : ∀ d, SpliceFixed (Tu d) (Tv d) (c d) (unitOrtho (c d))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y P : C(Square, (D → UnitSphere))) (R κ : ℝ) (hN : NeckSplice Y a b R κ)
      (hG : ∀ d, (neckSpliceData hN d).Good (Tu d) (Tv d) (c d) (unitOrtho (c d)))
      (hP : ∀ q d, rawPt (P q d) = ρ.rot d (q.2 : ℝ) *ᵥ rawPt (Y q d)) (z : Point), z ∈ S₀ →
      ∀ B : ℝ, 0 ≤ B → (∀ d, ‖fderivWithin ℝ (fun z ↦ rawPt (stripMap Y z d)) S₀ z‖ ≤ B) →
        ‖fderivWithin ℝ (stripMap (splicedRotationField ρ hN hF hG hP).matrixMap) S₀ z‖ ≤
          C * (B + 1) := by
  choose CTu hCTu0 hCTu using hTu
  choose CTv hCTv0 hCTv using hTv
  choose Cd hCd0 hCd using fun d : D ↦ exists_matrixFun_fderiv_bound (hF d)
  -- the fixed product `rot t * B * K` on a compact set
  let Φ (d : D) : ℝ × M₃ × M₃ → M₃ := fun p ↦ ρ.rot d p.1 * p.2.1 * p.2.2
  have hΦ (d : D) : ContDiff ℝ ∞ (Φ d) :=
    (((ρ.smooth d).comp contDiff_fst).mul contDiff_snd.fst).mul contDiff_snd.snd
  let Kc : Set (ℝ × M₃ × M₃) := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : M₃) 3 ×ˢ closedBall (0 : M₃) 9
  have hKc : IsCompact Kc :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  choose CΦ hCΦ0 hCΦ using fun d : D ↦ exists_fderiv_bound_of_compact (hΦ d) hKc
  let C₁ (d : D) : ℝ := CΦ d * (1 + Cd d * (2 + CTu d + CTv d))
  let C := ∑ d, C₁ d
  have hC₁0 (d : D) : 0 ≤ C₁ d := by
    have := hCΦ0 d; have := hCd0 d; have := hCTu0 d; have := hCTv0 d; positivity
  refine ⟨C, Finset.sum_nonneg fun d _ ↦ hC₁0 d, ?_⟩
  intro Y P R κ hN hG hP z hz B hB0 hB
  have hdart (d : D) :
      ‖fderivWithin ℝ (fun w ↦ splicedMatrix ρ hN hF hG d (stripParameter w.1, chordParameter w.2))
        S₀ z‖ ≤ C₁ d * (B + 1) := by
    let S := neckSpliceData hN d
    let T := neckTransport hN hF hG d
    let K := splicedConst ρ hN hF hG d
    let F : Point → ℝ × M₃ × M₃ := fun w ↦ (w.2, stripMap T.matrix (w.1 + -κ, w.2), K)
    have hEq : EqOn (fun w ↦ splicedMatrix ρ hN hF hG d (stripParameter w.1, chordParameter w.2))
        (Φ d ∘ F) S₀ := fun w hw ↦ splicedMatrix_strip ρ hN hF hG d hw
    rw [fderivWithin_congr' hEq hz]
    -- the translated spliced transport
    have hz' : ((z.1 + -κ, z.2) : Point) ∈ S₀ := hz
    have hdT : DifferentiableWithinAt ℝ (stripMap T.matrix) S₀ (z.1 + -κ, z.2) :=
      (T.smooth.differentiableOn (by simp)) _ hz'
    have hT := hasFDerivWithinAt_translate (-κ) hdT
    let LT := fderivWithin ℝ (stripMap T.matrix) S₀ (z.1 + -κ, z.2)
    have hF' : HasFDerivWithinAt F
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (LT.prod (0 : Point →L[ℝ] M₃))) S₀ z :=
      hasFDerivAt_snd.hasFDerivWithinAt.prodMk (hT.prodMk (hasFDerivWithinAt_const K z S₀))
    have hFz : F z ∈ Kc := by
      refine ⟨hz, mem_closedBall_zero_iff.mpr (norm_le_three_of_mem (T.orthogonal _)),
        mem_closedBall_zero_iff.mpr ?_⟩
      calc ‖K‖ ≤ ‖((T.matrix (backShift κ (mid, mid))))ᵀ‖ * ‖(ρ.rot d (mid : ℝ))ᵀ‖ := norm_mul_le _ _
        _ ≤ 3 * 3 := mul_le_mul (norm_le_three_of_mem (transpose_mem_of_mem (T.orthogonal _)))
            (norm_le_three_of_mem (transpose_mem_of_mem (ρ.mem d _))) (norm_nonneg _) (by norm_num)
        _ = 9 := by norm_num
    have hdΦ : DifferentiableAt ℝ (Φ d) (F z) := (hΦ d).differentiable (by simp) _
    have hcomp := hdΦ.hasFDerivAt.comp_hasFDerivWithinAt z hF'
    rw [hcomp.fderivWithin (uniqueDiffOn_closedStrip' z hz)]
    -- the derivative of the translated spliced transport
    have hU : ‖fderivWithin ℝ (fun w ↦ rawPt (stripMap S.U w)) S₀ (z.1 + -κ, z.2)‖ ≤ B := by
      have hdY : DifferentiableWithinAt ℝ (fun w ↦ rawPt (stripMap Y w d)) S₀ z :=
        ((hN.smooth d).differentiableOn (by simp)) z hz
      have hY' : DifferentiableWithinAt ℝ (fun w ↦ rawPt (stripMap Y w d)) S₀
          ((z.1 + -κ) + κ, z.2) := by
        rwa [neg_add_cancel_right]
      have htr := hasFDerivWithinAt_translate (z := ((z.1 + -κ, z.2) : Point)) κ hY'
      have he : (fun w : Point ↦ rawPt (stripMap S.U w)) =
          fun w ↦ rawPt (stripMap Y (w.1 + κ, w.2) d) := by
        funext w
        rw [show S.U = stripSphereCoordinate (compactStripShift κ Y) d from neckSpliceData_U hN d,
          stripMap_neck_coordinate]
      rw [he, htr.fderivWithin (uniqueDiffOn_closedStrip' _ hz')]
      have hzz : (((z.1 + -κ) + κ, z.2) : Point) = z := by
        ext <;> simp
      rw [hzz]
      exact hB d
    have hLT : ‖LT‖ ≤ Cd d * (B + CTu d + CTv d + 1) := by
      have h := hCd d S (hG d) _ hz'
      change ‖fderivWithin ℝ (stripMap T.matrix) S₀ (z.1 + -κ, z.2)‖ ≤ _ at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (hCd0 d))
      have h1 := hCTu d ((z.1 + -κ) + S.R, z.2) hz
      have h2 := hCTv d ((z.1 + -κ) + -S.R, z.2) hz
      linarith
    have hDF : ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).prod (LT.prod (0 : Point →L[ℝ] M₃))‖ ≤ 1 + ‖LT‖ := by
      rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, ContinuousLinearMap.opNorm_prod,
        Prod.norm_def, norm_zero]
      have := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
      have := norm_nonneg LT
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    have hΦb := hCΦ d _ hFz
    have h0 := hCd0 d
    have h1 := hCTu0 d
    have h2 := hCTv0 d
    have h3 := hCΦ0 d
    have hLT0 := norm_nonneg LT
    calc ‖(fderiv ℝ (Φ d) (F z)).comp
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (LT.prod (0 : Point →L[ℝ] M₃)))‖
        ≤ ‖fderiv ℝ (Φ d) (F z)‖ *
          ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).prod (LT.prod (0 : Point →L[ℝ] M₃))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ CΦ d * (1 + Cd d * (B + CTu d + CTv d + 1)) :=
          mul_le_mul hΦb (hDF.trans (by linarith)) (norm_nonneg _) h3
      _ ≤ C₁ d * (B + 1) := by
          change _ ≤ CΦ d * (1 + Cd d * (2 + CTu d + CTv d)) * (B + 1)
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ h3
          nlinarith [mul_nonneg h0 hB0, mul_nonneg (mul_nonneg h0 h1) hB0,
            mul_nonneg (mul_nonneg h0 h2) hB0]
  refine norm_fderivWithin_pi_le' (f := stripMap (splicedRotationField ρ hN hF hG hP).matrixMap)
    (fun d ↦ ?_) hz (mul_nonneg (Finset.sum_nonneg fun d _ ↦ hC₁0 d) (by linarith)) (fun d ↦ ?_)
  · exact (((splicedRotationField ρ hN hF hG hP).smooth d).differentiableOn (by simp)) z hz
  · refine (hdart d).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    exact Finset.single_le_sum (fun i _ ↦ hC₁0 i) (Finset.mem_univ d)

end Neck

end JainFirst.Unconditional.ContinuationBreakingFrames
