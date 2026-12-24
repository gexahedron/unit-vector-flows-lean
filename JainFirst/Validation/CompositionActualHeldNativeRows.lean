module
public import JainFirst.Unconditional.ContinuationEquationContinuity.FrameJointSmooth
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesNaturality
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingAssembly
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingClock
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingSplice
public import JainFirst.Unconditional.ContinuationBreakingFrames.NeckJet
public import JainFirst.StripGluingSmooth
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.StripDomain
import all TauCeti.Geometry.Symplectic.Floer.Pregluing
import Mathlib.Tactic
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected
public import JainFirst.Pairwise.NativeRelativeContinuationMovingTracks
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonRetained
public import JainFirst.Unconditional.ContinuationBreakingPreglue.EndCoordinates
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Splice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Coordinates
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation
public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedEndJets
public import JainFirst.Unconditional.ContinuationEndJets.ConsumerFit
public import JainFirst.Unconditional.StageGluing.Frames.Transport.Derivative
public import JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport

@[expose] public noncomputable section

/-!
# Actual moving composition frames at the fixed common sphere anchor

Retain the two *given* certified sphere transports. Read the exact raw
splice before normalizing at the moving midpoint. Right multiplication
by the inverse of the spatially constant auxiliary alignment costs at
most three in the actual matrix norm. No orthogonality of a general
source-coordinate change or of a planar shear is used.
-/


open Filter Function Manifold Matrix Metric Set TauCeti Topology WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationEquationContinuity
  JainFirst.Unconditional.StageGluing.Frames.Transport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Native.BlockG2 (lengthShift lengthShift_stripParameter)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "R²" => (EuclideanSpace ℝ (Fin 2))
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "S₀" => Floer.closedStrip

section Coordinate

variable {u v : C(Square,UnitSphere)} {Tu : SphereStripTransport u}
  {Tv : SphereStripTransport v} {c : UnitSphere} {f : Fin 3 → ℝ}

def rawRotation (S : SpliceData u v) (Tu : SphereStripTransport u)
    (Tv : SphereStripTransport v) (c : UnitSphere) (f : Fin 3 → ℝ) (q : Square) : M₃ :=
  spliceFrame (rawPt c) f (S.input Tu Tv f q)

theorem rawRotation_eq {S : SpliceData u v} (hG : S.Good Tu Tv c f) (q : Square) :
    rawRotation S Tu Tv c f q =
      S.matrixFun Tu Tv c f q * (S.align c)ᵀ := by
  have hA : S.align c ∈ SO₃ :=
    spherePairRotationMatrix_mem_specialOrthogonal (rawPt_dotProduct_self _) hG.2
  rw [rawRotation, SpliceData.matrixFun, Matrix.mul_assoc, mul_transpose_self_of_mem hA, Matrix.mul_one]

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.rawRotation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rawRotation_eq

/-- Off the cutoff both alignments are fixed component-end matrices.
The transfer through the actual spherical rotation is valid also on
the transition, including the closed rails. -/
theorem rawRotation_spec {S : SpliceData u v} (hF : SpliceFixed Tu Tv c f)
    (hG : S.Good Tu Tv c f) :
    Continuous (rawRotation S Tu Tv c f) ∧
    ContDiffOn ℝ ∞ (fun z : Point ↦ rawRotation S Tu Tv c f
      (stripParameter z.1,chordParameter z.2)) S₀ ∧
    ∀ q : Square, rawRotation S Tu Tv c f q ∈ SO₃ ∧
      rawRotation S Tu Tv c f q *ᵥ rawPt c = rawPt (S.U q) ∧
      ((q.1 : ℝ) ≤ stripParameter (-1) → rawRotation S Tu Tv c f q =
        Tu.matrix (lengthShift S.R q.1,q.2) * (endLeft Tu)ᵀ) ∧
      ((stripParameter 1 : ℝ) ≤ q.1 → rawRotation S Tu Tv c f q =
        Tv.matrix (lengthShift (-S.R) q.1,q.2) * (endRight Tv)ᵀ) := by
  have he : rawRotation S Tu Tv c f = fun q ↦ S.matrixFun Tu Tv c f q * (S.align c)ᵀ :=
    funext (rawRotation_eq hG)
  refine ⟨?_,?_,fun q ↦ ⟨?_,?_,?_,?_⟩⟩
  · rw [he]
    exact (SpliceData.continuous_matrixFun hG).mul continuous_const
  · rw [he]
    exact (SpliceData.smooth_matrixFun hG).mul contDiffOn_const
  · exact spliceFrame_mem (rawPt_dotProduct_self c) hF.f_unit hF.cf (rawPt_dotProduct_self (S.U q))
      (ne_of_gt (lt_of_lt_of_le (by norm_num) (hG.1 q)))
  · rw [rawRotation, spliceFrame_mulVec (rawPt_dotProduct_self c) hF.cf]
    rfl
  · intro hq
    rw [rawRotation, SpliceData.input_eq_left (S := S) (q := q) hF hq, spliceFrame_left (SpliceData.leftRot_mem _)
      (rawPt_dotProduct_self c) hF.f_unit hF.cf]
  · intro hq
    rw [rawRotation, SpliceData.input_eq_right (S := S) (q := q) hF hq, spliceFrame_right (SpliceData.rightRot_mem _)
      (rawPt_dotProduct_self c) hF.f_unit hF.cf]

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.rawRotation_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rawRotation_spec

/-- Bound before choosing the length, neck map or displacement. -/
theorem rawRotation_bound (hF : SpliceFixed Tu Tv c f)
    {U V : ℝ} (hU : ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap Tu.matrix) S₀ z‖ ≤ U)
    (hV : ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap Tv.matrix) S₀ z‖ ≤ V) (B : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ S : SpliceData u v, S.Good Tu Tv c f → ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun w ↦ rawPt (stripMap S.U w)) S₀ z‖ ≤ B →
      ‖fderivWithin ℝ (fun w : Point ↦ rawRotation S Tu Tv c f
        (stripParameter w.1, chordParameter w.2)) S₀ z‖ ≤ C := by
  obtain ⟨C,hC,hD⟩ := exists_matrixFun_fderiv_bound hF
  refine ⟨max 0 (3 * (C * (B + U + V + 1))), le_max_left _ _, ?_⟩
  intro S hG z hz hB
  let F : Point → M₃ := fun w ↦ S.matrixFun Tu Tv c f (stripParameter w.1,chordParameter w.2)
  let M := mulRightCLM (S.align c)ᵀ
  have hM : ‖M‖ ≤ 3 := (norm_mulRightCLM_le _).trans
    (norm_le_three_of_mem (transpose_mem_of_mem
      (spherePairRotationMatrix_mem_specialOrthogonal (rawPt_dotProduct_self _) hG.2)))
  have hF' : DifferentiableWithinAt ℝ F S₀ z :=
    (SpliceData.smooth_matrixFun hG).differentiableOn (by simp) z hz
  have he : (fun w : Point ↦ rawRotation S Tu Tv c f
      (stripParameter w.1,chordParameter w.2)) = M ∘ F :=
    funext fun _ ↦ rawRotation_eq hG _
  have hFD : ‖fderivWithin ℝ F S₀ z‖ ≤ C * (B + U + V + 1) :=
    (hD S hG z hz).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add hB (hU (z.1 + S.R,z.2) hz))
        (hV (z.1 + -S.R,z.2) hz)) le_rfl) hC)
  rw [he, (M.hasFDerivAt.comp_hasFDerivWithinAt z hF'.hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_closedStrip' z hz)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hM hFD (norm_nonneg _) (by norm_num)).trans (le_max_right _ _))

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.rawRotation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rawRotation_bound

end Coordinate

section CenteredSphereRows

variable {E : Type} [Fintype E]
variable {a b : C(Square, E → UnitSphere)}
  {Ta : ∀ d, SphereStripTransport (stripSphereCoordinate a d)}
  {Tb : ∀ d, SphereStripTransport (stripSphereCoordinate b d)}
  {c : E → UnitSphere}

/-- A coordinate of the true 2τ, centred-at-zero splice. No shift of
the weight, nor any secondary parameter, appears here. -/
def centeredData {Y : C(Square, E → UnitSphere)} {τ : ℝ}
    (hN : JainFirst.Unconditional.ContinuationBreakingFrames.NeckSplice
      (D := E) Y a b (2 * τ) 0) (d : E) :
    JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData
      (stripSphereCoordinate a d) (stripSphereCoordinate b d) where
  U := stripSphereCoordinate Y d
  R := τ
  left q hq := by
    have h := hN.left q (by simpa only [zero_sub] using hq)
    rw [show 2*τ/2-0 = τ by ring] at h
    exact congrFun h d
  right q hq := by
    have h := hN.right q (by simpa only [zero_add] using hq)
    rw [show -(2*τ/2)-0 = -τ by ring] at h
    exact congrFun h d
  smooth := by
    refine (hN.smooth d).congr fun z _ ↦ ?_
    simp only [JainFirst.Floer.stripMap, stripSphereCoordinate_apply_eq]

/-- The original fixed transports, actual preglue, actual cutoff, and
all columns are retained on the entire strip, not just on its ends. -/
structure RawLaws (Ta : ∀ d, SphereStripTransport (stripSphereCoordinate a d))
    (Tb : ∀ d, SphereStripTransport (stripSphereCoordinate b d)) (c : E → UnitSphere)
    (Y : ℝ → C(Square, E → UnitSphere)) (τ : ℝ) (M : C(Square, E → M₃)) : Prop where
  smooth : ContDiffOn ℝ ∞ (stripMap M) S₀
  orthogonal : ∀ q d, M q d ∈ SO₃
  carries : ∀ q d, M q d *ᵥ rawPt (c d) = rawPt (Y τ q d)
  raw : ∀ d z, stripMap M z d =
    spliceFrame (rawPt (c d)) (unitOrtho (c d))
      (jointSpliceInput (fun L ↦ Y (L/2)) (fun _ ↦ 0) Ta Tb c d (2*τ,z))
  left : ∀ d (q : Square), (q.1 : ℝ) ≤ stripParameter (-1) →
    M q d = (Ta d).matrix (lengthShift τ q.1,q.2) * (endLeft (Ta d))ᵀ
  right : ∀ d (q : Square), (stripParameter 1 : ℝ) ≤ q.1 →
    M q d = (Tb d).matrix (lengthShift (-τ) q.1,q.2) * (endRight (Tb d))ᵀ

theorem centered_raw_laws (Y : ℝ → C(Square, E → UnitSphere)) {τ : ℝ}
    (hN : NeckSplice (D := E) (Y τ) a b (2 * τ) 0)
    (hF : ∀ d, SpliceFixed (Ta d) (Tb d) (c d) (unitOrtho (c d)))
    (hG : ∀ d, (centeredData hN d).Good (Ta d) (Tb d) (c d) (unitOrtho (c d))) :
    ∃ M : C(Square,E → M₃), RawLaws Ta Tb c Y τ M ∧
      ∀ q d, M q d = rawRotation (centeredData hN d) (Ta d) (Tb d) (c d) (unitOrtho (c d)) q := by
  have H := fun d ↦ rawRotation_spec (hF d) (hG d)
  let M : C(Square,E → M₃) :=
    ⟨fun q d ↦ rawRotation (centeredData hN d) (Ta d) (Tb d) (c d) (unitOrtho (c d)) q,
      continuous_pi fun d ↦ (H d).1⟩
  refine ⟨M, ⟨contDiffOn_pi.2 fun d ↦ (H d).2.1, fun q d ↦ ((H d).2.2 q).1,
    fun q d ↦ ((H d).2.2 q).2.1,?_,fun d q ↦ ((H d).2.2 q).2.2.1,
    fun d q ↦ ((H d).2.2 q).2.2.2⟩,fun _ _ ↦ rfl⟩
  intro d z
  change rawRotation (centeredData hN d) (Ta d) (Tb d) (c d) (unitOrtho (c d))
    (stripParameter z.1,chordParameter z.2) = _
  rw [rawRotation, SpliceData.input_strip]
  simp only [jointSpliceInput,SpliceData.inputStrip,sub_zero,show 2*τ/2 = τ by ring]
  rfl

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.centered_raw_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centered_raw_laws

/-- Use the two given certificates, not a new choice of axes or fields. -/
theorem exists_centered_raw_family
    (hTa : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate a d) (Ta d).matrix)
    (hTb : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate b d) (Tb d).matrix)
    (ha : ∀ d, ContMDiffOn 𝓘(ℝ,Point) (𝓡 2) ∞ (stripMap (stripSphereCoordinate a d)) S₀)
    (hb : ∀ d, ContMDiffOn 𝓘(ℝ,Point) (𝓡 2) ∞ (stripMap (stripSphereCoordinate b d)) S₀)
    {Ba Bb : ℝ}
    (hBa : ∀ d, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun z ↦ rawPt (stripMap (stripSphereCoordinate a d) z)) S₀ z‖ ≤ Ba)
    (hBb : ∀ d, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun z ↦ rawPt (stripMap (stripSphereCoordinate b d) z)) S₀ z‖ ≤ Bb)
    (hea : ∀ t, a (chordFinish,t) = c) (heb : ∀ t, b (chordStart,t) = c)
    (Y : ℝ → C(Square, E → UnitSphere))
    (hN : ∀ᶠ τ in atTop, NeckSplice (D := E) (Y τ) a b (2 * τ) 0)
    (hclose : ∀ η : ℝ, 0 < η → ∀ᶠ τ in atTop, ∀ z ∈ S₀, |z.1| ≤ 1 →
      dist (stripMap (Y τ) z) c ≤ η)
    {B : ℝ} (hB : ∀ᶠ τ in atTop, ∀ d, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun z ↦ rawPt (stripMap (Y τ) z d)) S₀ z‖ ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ τ in atTop, ∃ M : C(Square,E → M₃), RawLaws Ta Tb c Y τ M ∧
      ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap M) S₀ z‖ ≤ C := by
  classical
  have hF (d : E) : SpliceFixed (Ta d) (Tb d) (c d) (unitOrtho (c d)) :=
    spliceFixed_of_ends (Ta d) (Tb d)
      (fun t ↦ by rw [stripSphereCoordinate_apply_eq, hea t])
      (fun t ↦ by rw [stripSphereCoordinate_apply_eq, heb t])
  have hCd (d : E) : ∃ C ≥ (0 : ℝ), ∀ S : SpliceData
      (stripSphereCoordinate a d) (stripSphereCoordinate b d),
      S.Good (Ta d) (Tb d) (c d) (unitOrtho (c d)) → ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun w ↦ rawPt (stripMap S.U w)) S₀ z‖ ≤ B →
      ‖fderivWithin ℝ (fun w : Point ↦ rawRotation S (Ta d) (Tb d) (c d)
        (unitOrtho (c d)) (stripParameter w.1,chordParameter w.2)) S₀ z‖ ≤ C := by
    obtain ⟨U,_,hU⟩ := (hTa d).exists_globalFirstJetBound (B := max Ba 0)
      (contMDiff_unitSphere_raw.comp_contMDiffOn (ha d)).contDiffOn (Ta d).smooth
      (le_max_right _ _) (fun z hz ↦ (hBa d z hz).trans (le_max_left _ _))
    obtain ⟨V,_,hV⟩ := (hTb d).exists_globalFirstJetBound (B := max Bb 0)
      (contMDiff_unitSphere_raw.comp_contMDiffOn (hb d)).contDiffOn (Tb d).smooth
      (le_max_right _ _) (fun z hz ↦ (hBb d z hz).trans (le_max_left _ _))
    exact rawRotation_bound (hF d) hU hV B
  choose C hC hD using hCd
  choose η hη R hW using fun d : E ↦ exists_window_control (hF d) one_pos
  have hcl : ∀ᶠ τ in atTop, ∀ d, ∀ z ∈ S₀, |z.1| ≤ 1 →
      dist (stripMap (Y τ) z) c ≤ η d := eventually_all.2 fun d ↦ hclose (η d) (hη d)
  have hR : ∀ᶠ τ in atTop, ∀ d, R d ≤ τ := eventually_all.2 fun d ↦ eventually_ge_atTop _
  have hsum : 0 ≤ ∑ d, C d := Finset.sum_nonneg fun d _ ↦ hC d
  refine ⟨∑ d, C d,hsum,?_⟩
  filter_upwards [hN,hcl,hR,hB] with τ hNτ hclτ hRτ hBτ
  have hG (d : E) : (centeredData hNτ d).Good (Ta d) (Tb d) (c d) (unitOrtho (c d)) := by
    refine (hW d (centeredData hNτ d) (hRτ d) ?_).1
    intro z hz hw
    exact (dist_le_pi_dist _ _ d).trans (hclτ d z hz hw)
  obtain ⟨M,hM,hMe⟩ := centered_raw_laws Y hNτ hF hG
  refine ⟨M,hM,fun z hz ↦ norm_fderivWithin_pi_le' ?_ hz hsum ?_⟩
  · intro d
    have he : (fun w ↦ stripMap M w d) = fun w : Point ↦
        rawRotation (centeredData hNτ d) (Ta d) (Tb d) (c d) (unitOrtho (c d))
          (stripParameter w.1,chordParameter w.2) := funext fun _ ↦ hMe _ d
    rw [he]
    exact ((rawRotation_spec (hF d) (hG d)).2.1.differentiableOn (by simp)) z hz
  · intro d
    have he : (fun w ↦ stripMap M w d) = fun w : Point ↦
        rawRotation (centeredData hNτ d) (Ta d) (Tb d) (c d) (unitOrtho (c d))
          (stripParameter w.1,chordParameter w.2) := funext fun _ ↦ hMe _ d
    rw [he]
    exact (hD d _ (hG d) z hz (hBτ d z hz)).trans
      (Finset.single_le_sum (fun d _ ↦ hC d) (Finset.mem_univ _))

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.exists_centered_raw_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_centered_raw_family

end CenteredSphereRows

/-!
# A held round-trip preglue: uniform physical range, two translated jets

No replacement of the physical family. The input is its literal cut in
the common chart at the constant matching chord. The Hamiltonian of the
matched end is zero, not the one on the two components. The parameter
is the physical half-length; no gauge, weight or phase is changed here.
-/
local notation "Width" => Icc (0 : ℝ) 1
local notation "β" => TauCeti.Floer.pregluingCutoff

section Physical

variable {E H M A V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {γ : C(ChordInterval, M)} {C : ChordFlowCoordinates P L₀ L₁ γ V}
  {a b : C(Square,M)} {Y : ℝ → C(Square,M)}

/-- Literal compactified formula for the supplied physical family. -/
def HeldCut (C : ChordFlowCoordinates P L₀ L₁ γ V) (a b : C(Square,M))
    (Y : ℝ → C(Square,M)) : Prop :=
  ∀ᶠ τ in atTop, ∀ p : Square, Y τ p = compactifyStrip
    (StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph (stripMap a) (stripMap b) τ)
    (compactStripShift τ a) (compactStripShift (-τ) b) p

theorem held_exterior (hY : HeldCut C a b Y) :
    ∀ᶠ τ in atTop,
      (∀ z ∈ S₀, stripMap (Y τ) z =
        StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph (stripMap a) (stripMap b) τ z) ∧
      (∀ p : Square, p.1 ≤ stripParameter (-1) →
        Y τ p = a (lengthShift τ p.1,p.2)) ∧
      (∀ p : Square, stripParameter 1 ≤ p.1 →
        Y τ p = b (lengthShift (-τ) p.1,p.2)) := by
  unfold HeldCut at hY
  filter_upwards [hY] with τ hτ
  let f := StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph (stripMap a) (stripMap b) τ
  have hl : ∀ z ∈ S₀, z.1 ≤ -1 → f z = stripMap (compactStripShift τ a) z := by
    intro z _ hz
    rw [stripMap_compactStripShift]
    exact (StripGluing.chartPreglue_left C.chart.toOpenPartialHomeomorph (stripMap a) (stripMap b)
      (R := τ) hz).trans
      (congrArg (stripMap a) (Prod.ext rfl (add_zero z.2)))
  have hr : ∀ z ∈ S₀, 1 ≤ z.1 → f z = stripMap (compactStripShift (-τ) b) z := by
    intro z _ hz
    rw [stripMap_compactStripShift]
    exact (StripGluing.chartPreglue_right C.chart.toOpenPartialHomeomorph (stripMap a) (stripMap b)
      (R := τ) hz).trans
      (congrArg (stripMap b) (Prod.ext (sub_eq_add_neg z.1 τ) (sub_zero z.2)))
  refine ⟨fun z hz ↦ ?_,fun p hp ↦ ?_,fun p hp ↦ ?_⟩
  · exact (hτ (stripParameter z.1,chordParameter z.2)).trans
      (compactifyStrip_stripParameter f _ _ hz)
  · rw [hτ,compactifyStrip_eq_left hl p hp,compactStripShift_apply]
  · rw [hτ,compactifyStrip_eq_right hr p hp,compactStripShift_apply]

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms held_exterior

/-- Both cutoff walls are interior to the buffer. The inverse-chart
formula still holds at them, by the respective source incidences. -/
theorem held_buffer (hY : HeldCut C a b Y)
    (hea : ∀ t, a (chordFinish,t) = γ chordStart)
    (heb : ∀ t, b (chordStart,t) = γ chordStart)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in atTop, ∀ z ∈ S₀, |z.1| ≤ 2 →
      stripMap a (z + (τ,0)) ∈ C.chart.source ∧
      stripMap b (z - (τ,0)) ∈ C.chart.source ∧
      ‖C.chart (stripMap a (z + (τ,0)))‖ < ε ∧
      ‖C.chart (stripMap b (z - (τ,0)))‖ < ε ∧
      stripMap (Y τ) z = C.chart.toOpenPartialHomeomorph.symm
        (β z.1 • C.chart (stripMap a (z + (τ,0))) +
         β (-z.1) • C.chart (stripMap b (z - (τ,0)))) := by
  let ψ := C.chart.toOpenPartialHomeomorph
  filter_upwards [held_exterior hY, StripGluing.eventually_commonChart_neck ψ
    C.center_mem C.center_zero (tendsto_stripMap_atTop_of_face a hea)
    (tendsto_stripMap_atBot_of_face b heb) hε] with τ he hn
  intro z hz hz2
  obtain ⟨hu,hv,ha,hb⟩ := hn z ⟨abs_le.mp hz2,hz⟩
  refine ⟨hu,hv,ha,hb,?_⟩
  rw [he.1 z hz]
  change StripGluing.chartPreglue ψ (stripMap a) (stripMap b) τ z =
    ψ.symm (β z.1 • ψ (stripMap a (z + (τ,0))) + β (-z.1) • ψ (stripMap b (z - (τ,0))))
  by_cases hl : z.1 ≤ -1
  · rw [StripGluing.chartPreglue_left _ _ _ hl, TauCeti.Floer.pregluingCutoff_of_le_neg_one hl,
      TauCeti.Floer.pregluingCutoff_of_one_le (by linarith),one_smul,zero_smul,add_zero,
      ψ.left_inv hu]
  by_cases hr : 1 ≤ z.1
  · rw [StripGluing.chartPreglue_right _ _ _ hr, TauCeti.Floer.pregluingCutoff_of_one_le hr,
      TauCeti.Floer.pregluingCutoff_of_le_neg_one (by linarith),zero_smul,one_smul,zero_add,
      ψ.left_inv hv]
  simp only [StripGluing.chartPreglue,hl,hr,↓reduceIte,TauCeti.Floer.preglue,Function.comp_apply,
    sub_zero,zero_add]

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms held_buffer

theorem held_compact [FiniteDimensional ℝ V] (hY : HeldCut C a b Y)
    (hea : ∀ t, a (chordFinish,t) = γ chordStart)
    (heb : ∀ t, b (chordStart,t) = γ chordStart) :
    ∃ KP : Set M, IsCompact KP ∧ range a ⊆ KP ∧ range b ⊆ KP ∧
      ∀ᶠ τ in atTop, ∀ p, Y τ p ∈ KP := by
  obtain ⟨ε,hε,hball⟩ := exists_closedBall_subset_target C
  let ψ := C.chart.toOpenPartialHomeomorph
  have hK : IsCompact (ψ.symm '' closedBall (0 : V) (2*ε)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hball)
  refine ⟨range a ∪ range b ∪ ψ.symm '' closedBall (0 : V) (2*ε),
    ((isCompact_range a.continuous).union (isCompact_range b.continuous)).union hK,
    fun _ h ↦ Or.inl (Or.inl h),fun _ h ↦ Or.inl (Or.inr h),?_⟩
  filter_upwards [held_exterior hY,held_buffer hY hea heb hε] with τ he hn
  intro p
  by_cases hl : p.1 ≤ stripParameter (-1)
  · rw [he.2.1 p hl]
    exact Or.inl (Or.inl (mem_range_self _))
  by_cases hr : stripParameter 1 ≤ p.1
  · rw [he.2.2 p hr]
    exact Or.inl (Or.inr (mem_range_self _))
  obtain ⟨s,hs₁,hs₂,hp⟩ := exists_finite_between (lt_of_not_ge hl) (lt_of_not_ge hr)
  have hstrip : Y τ p = stripMap (Y τ) (s,(p.2 : ℝ)) := by
    rw [hp]
    change _ = Y τ (stripParameter s,chordParameter (p.2 : ℝ))
    rw [show chordParameter (p.2 : ℝ) = p.2 from projIcc_val zero_le_one p.2]
  obtain ⟨_,_,ha,hb,hc⟩ := hn (s,(p.2 : ℝ)) p.2.property
    (show |s| ≤ 2 from abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [hstrip,hc]
  exact Or.inr ⟨_,mem_closedBall_zero_iff.mpr (norm_cutoff_combination_lt ha hb s).le,rfl⟩

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms held_compact

theorem held_neck_close (hY : HeldCut C a b Y)
    (hea : ∀ t, a (chordFinish,t) = γ chordStart)
    (heb : ∀ t, b (chordStart,t) = γ chordStart) :
    ∀ η : ℝ, 0 < η → ∀ᶠ τ in atTop, ∀ z ∈ S₀, |z.1| ≤ 1 →
      dist (stripMap (Y τ) z) (γ chordStart) ≤ η := by
  let ψ := C.chart.toOpenPartialHomeomorph
  have h0 : (0 : V) ∈ ψ.target := by
    rw [← C.center_zero]
    exact ψ.map_source C.center_mem
  have hi : ψ.symm 0 = γ chordStart := by
    rw [← C.center_zero]
    exact ψ.left_inv C.center_mem
  intro η hη
  obtain ⟨r,hr,hcont⟩ := Metric.continuousAt_iff.mp (ψ.continuousAt_symm h0) η hη
  filter_upwards [held_buffer hY hea heb (half_pos hr)] with τ hn
  intro z hz h1
  obtain ⟨_,_,ha,hb,he⟩ := hn z hz (h1.trans (by norm_num))
  rw [he,← hi]
  apply le_of_lt
  apply hcont
  rw [dist_zero_right]
  exact (norm_cutoff_combination_lt ha hb z.1).trans_eq (by ring)

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_neck_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms held_neck_close

/-- Ambient first derivative of the *given* splice. Both translated
components contribute on the neck. A larger buffer gives the actual
within-derivative even at the cutoff walls and on both rails. -/
theorem held_jet [FiniteDimensional ℝ E] [I.Boundaryless]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ V]
    (i : SmoothEmbedding I 𝓘(ℝ,A) ∞ M A)
    (hY : HeldCut C a b Y)
    (hea : ∀ t, a (chordFinish,t) = γ chordStart)
    (heb : ∀ t, b (chordStart,t) = γ chordStart)
    (ha : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap a) S₀)
    (hb : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap b) S₀)
    {Ba Bb : ℝ}
    (hBa : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ i (stripMap a w)) S₀ z‖ ≤ Ba)
    (hBb : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ i (stripMap b w)) S₀ z‖ ≤ Bb) :
    ∃ B : ℝ, ∀ᶠ τ in atTop, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun w ↦ i (stripMap (Y τ) w)) S₀ z‖ ≤ B := by
  let _ : Nonempty M := ⟨γ chordStart⟩
  let ψ := C.chart
  obtain ⟨W, hW, hrange, -, ρ, hρ, hρi⟩ := i.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let g : V → A := fun v ↦ i (ψ.toOpenPartialHomeomorph.symm v)
  have hg : ContDiffOn ℝ ∞ g ψ.target :=
    (i.contMDiff.comp_contMDiffOn ψ.contMDiffOn_invFun).contDiffOn
  let O : Set A := W ∩ ρ ⁻¹' ψ.source
  have hO : IsOpen O := hρ.continuousOn.isOpen_inter_preimage hW ψ.open_source
  let h : A → V := fun a ↦ ψ (ρ a)
  have hh : ContDiffOn ℝ ∞ h O :=
    (ψ.contMDiffOn_toFun.comp (hρ.mono inter_subset_left) (fun a ha ↦ ha.2)).contDiffOn
  obtain ⟨ε, hε, hball⟩ := exists_closedBall_subset_target C
  have hsymm : ContinuousOn ψ.toOpenPartialHomeomorph.symm (closedBall (0 : V) ε) :=
    ψ.toOpenPartialHomeomorph.continuousOn_symm.mono
      ((closedBall_subset_closedBall (by linarith)).trans hball)
  let K₁ : Set M := ψ.toOpenPartialHomeomorph.symm '' closedBall (0 : V) ε
  have hK₁ : IsCompact K₁ := (isCompact_closedBall _ _).image_of_continuousOn hsymm
  let K' : Set A := i '' K₁
  have hK' : IsCompact K' := hK₁.image i.contMDiff.continuous
  have hball' : ∀ v ∈ closedBall (0 : V) ε, v ∈ ψ.target :=
    fun v hv ↦ hball (closedBall_subset_closedBall (by linarith) hv)
  have hK'O : K' ⊆ O := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨hrange (mem_range_self _), ?_⟩
    change ρ (i (ψ.toOpenPartialHomeomorph.symm v)) ∈ ψ.source
    rw [hρi]
    exact ψ.toOpenPartialHomeomorph.map_target (hball' v hv)
  have hsmall : ∀ p ∈ K', ‖h p‖ ≤ ε := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    change ‖ψ (ρ (i (ψ.toOpenPartialHomeomorph.symm v)))‖ ≤ ε
    rw [hρi]
    change ‖ψ.toOpenPartialHomeomorph (ψ.toOpenPartialHomeomorph.symm v)‖ ≤ ε
    rw [ψ.toOpenPartialHomeomorph.right_inv (hball' v hv)]
    exact mem_closedBall_zero_iff.mp hv
  obtain ⟨Cs, hCs0, hCs⟩ := exists_chartSpliceMap_bound ψ.open_target hO hg hh hK' hK'O hball hsmall
  have hmemK' : ∀ q : M, q ∈ ψ.source → ‖ψ q‖ < ε → i q ∈ K' := by
    intro q hq hq'
    refine ⟨q, ⟨ψ q, mem_closedBall_zero_iff.mpr hq'.le, ?_⟩, rfl⟩
    exact ψ.toOpenPartialHomeomorph.left_inv hq
  have hda : DifferentiableOn ℝ (fun z ↦ i (stripMap a z)) S₀ :=
    (i.contMDiff.comp_contMDiffOn ha).contDiffOn.differentiableOn (by simp)
  have hdb : DifferentiableOn ℝ (fun z ↦ i (stripMap b z)) S₀ :=
    (i.contMDiff.comp_contMDiffOn hb).contDiffOn.differentiableOn (by simp)
  refine ⟨max (max Ba Bb) (Cs * (1 + max Ba 0 + max Bb 0)),?_⟩
  filter_upwards [held_exterior hY,held_buffer hY hea heb hε] with τ he hn
  let f : Point → A := fun z ↦ i (stripMap (Y τ) z)
  let u : Point → A := fun z ↦ i (stripMap a (z + (τ,0)))
  let v : Point → A := fun z ↦ i (stripMap b (z - (τ,0)))
  let G := chartSpliceMap g h
  have hU (z : Point) (hz : z ∈ S₀) :
      HasFDerivWithinAt u (fderivWithin ℝ (fun w ↦ i (stripMap a w)) S₀ (z.1 + τ,z.2))
        S₀ z := by
    have hu : u = fun w : Point ↦ i (stripMap a (w.1 + τ,w.2)) := by
      funext w
      exact congrArg (fun p ↦ i (stripMap a p)) (Prod.ext rfl (add_zero w.2))
    rw [hu]
    exact hasFDerivWithinAt_translate τ (hda (z.1 + τ,z.2) hz)
  have hV (z : Point) (hz : z ∈ S₀) :
      HasFDerivWithinAt v (fderivWithin ℝ (fun w ↦ i (stripMap b w)) S₀ (z.1 + -τ,z.2))
        S₀ z := by
    have hv : v = fun w : Point ↦ i (stripMap b (w.1 + -τ,w.2)) := by
      funext w
      exact congrArg (fun p ↦ i (stripMap b p)) (Prod.ext (sub_eq_add_neg w.1 τ) (sub_zero w.2))
    rw [hv]
    exact hasFDerivWithinAt_translate (-τ) (hdb (z.1 + -τ,z.2) hz)
  have hband (z : Point) (hz : z ∈ S₀) (h2 : |z.1| ≤ 2) :
      f z = G ((z.1 + 0,z.2),u z,v z) := by
    change i (stripMap (Y τ) z) = i (ψ.toOpenPartialHomeomorph.symm
      (β (z.1 + 0) • ψ (ρ (i (stripMap a (z + (τ,0))))) +
       β (-(z.1 + 0)) • ψ (ρ (i (stripMap b (z - (τ,0)))))))
    rw [add_zero,hρi,hρi,(hn z hz h2).2.2.2.2]
  intro z hz
  change ‖fderivWithin ℝ f S₀ z‖ ≤ _
  have hU' : ‖fderivWithin ℝ u S₀ z‖ ≤ Ba := by
    rw [(hU z hz).fderivWithin (uniqueDiffOn_closedStrip' z hz)]
    exact hBa _ hz
  have hV' : ‖fderivWithin ℝ v S₀ z‖ ≤ Bb := by
    rw [(hV z hz).fderivWithin (uniqueDiffOn_closedStrip' z hz)]
    exact hBb _ hz
  by_cases h1 : |z.1| < 3 / 2
  · have hEq : f =ᶠ[𝓝[S₀] z] fun w ↦ G ((w.1 + 0,w.2),u w,v w) := by
      have hO' : IsOpen {w : Point | |w.1| < 3 / 2} :=
        isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hO'.mem_nhds h1)]
        with w hw hw'
      exact hband w hw (le_of_lt (lt_of_lt_of_le hw' (by norm_num)))
    rw [hEq.fderivWithin_eq_of_mem hz]
    obtain ⟨hu,hv,hx,hy,_⟩ := hn z hz (h1.le.trans (by norm_num))
    have hmem : ((z.1 + 0,z.2),u z,v z) ∈ (Icc (-2 : ℝ) 2 ×ˢ Width) ×ˢ K' ×ˢ K' := by
      obtain ⟨h₁,h₂⟩ := abs_lt.mp h1
      exact ⟨⟨⟨by linarith,by linarith⟩,hz⟩,hmemK' _ hu hx,hmemK' _ hv hy⟩
    obtain ⟨hGd,hGb⟩ := hCs _ hmem
    have hbnd := norm_fderivWithin_chartSplice_le (G := G) 0 hz hGd
      (hU z hz).differentiableWithinAt (hV z hz).differentiableWithinAt
    exact hbnd.trans ((mul_le_mul hGb
      (add_le_add (add_le_add le_rfl (hU'.trans (le_max_left _ 0))) (hV'.trans (le_max_left _ 0)))
      (by positivity) hCs0).trans (le_max_right _ _))
  rcases lt_abs.mp (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3 / 2) (not_lt.mp h1)) with h2 | h2
  · have hEq : f =ᶠ[𝓝[S₀] z] v := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (continuousAt_const.eventually_lt continuous_fst.continuousAt h2)] with w hw hw'
      exact congrArg i ((he.1 w hw).trans (StripGluing.chartPreglue_right _ _ _ hw'.le))
    rw [hEq.fderivWithin_eq_of_mem hz]
    exact hV'.trans ((le_max_right _ _).trans (le_max_left _ _))
  · have hEq : f =ᶠ[𝓝[S₀] z] u := by
      have hl : z.1 < -1 := by linarith
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (continuous_fst.continuousAt.eventually_lt continuousAt_const hl)] with w hw hw'
      exact congrArg i ((he.1 w hw).trans (StripGluing.chartPreglue_left _ _ _ hw'.le))
    rw [hEq.fderivWithin_eq_of_mem hz]
    exact hU'.trans ((le_max_left _ _).trans (le_max_left _ _))

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms held_jet

end Physical

section Moving

variable {D : Type} [Fintype D]

variable {form : SmoothTwoForm (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ)
        (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))} {P : StripData form}
  {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))} {γ : C(ChordInterval,(CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {C : ChordFlowCoordinates P L₀ L₁ γ V}
  {a b : C(Square,(CobordismFixedBoundaryAmbient (D → UnitSphere)))} {Y : ℝ → C(Square,(CobordismFixedBoundaryAmbient (D → UnitSphere)))}

/-- The original full chord and the held physical formula produce the
compact set, both complete shifts, the raw sphere first-jet cap and
window convergence at the fixed matching point. No frame is reselected. -/
theorem held_moving_cut_inputs
    (hY : HeldCut C a b Y)
    (hH : ∀ t x, P.hamiltonian (t,x) = 0)
    (hea : ∀ t, a (chordFinish,t) = γ t)
    (heb : ∀ t, b (chordStart,t) = γ t)
    (ha : ContMDiffOn 𝓘(ℝ,Point) (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ)
        (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D)) ∞ (stripMap a) S₀)
    (hb : ContMDiffOn 𝓘(ℝ,Point) (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ)
        (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D)) ∞ (stripMap b) S₀)
    {Ba Bb : ℝ}
    (hBa : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ (cobordismFixedBoundary_fullAmbientInclusion D) (stripMap a w)) S₀ z‖ ≤ Ba)
    (hBb : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ (cobordismFixedBoundary_fullAmbientInclusion D) (stripMap b w)) S₀ z‖ ≤ Bb) :
    ∃ (KP : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))) (B : ℝ), IsCompact KP ∧ range a ⊆ KP ∧ range b ⊆ KP ∧
      (∀ t, sphereCoordsC a (chordFinish,t) = sphereCoords (γ chordStart)) ∧
      (∀ t, sphereCoordsC b (chordStart,t) = sphereCoords (γ chordStart)) ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ τ in atTop, ∀ z ∈ S₀, |z.1| ≤ 1 →
        dist (stripMap (sphereCoordsC (Y τ)) z) (sphereCoords (γ chordStart)) ≤ η) ∧
      ∀ᶠ τ in atTop,
        (∀ p, Y τ p ∈ KP) ∧
        ContMDiffOn 𝓘(ℝ,Point) (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ)
        (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D)) ∞ (stripMap (Y τ)) S₀ ∧
        (∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ (cobordismFixedBoundary_fullAmbientInclusion D) (stripMap (Y τ) w)) S₀ z‖ ≤ B) ∧
        NeckSplice (D := Bool ⊕ D) (sphereCoordsC (Y τ)) (sphereCoordsC a) (sphereCoordsC b) (2*τ) 0 ∧
        ∀ i, ∀ z ∈ S₀,
          ‖fderivWithin ℝ (fun w ↦ rawPt (stripMap (sphereCoordsC (Y τ)) w i)) S₀ z‖ ≤
            sphereProjBound D * max B 0 := by
  have hc (t : ChordInterval) : γ t = γ chordStart :=
    (C.chord_eq t).trans (zeroCoordinates_flow_eq C hH t.property _)
  have ea := fun t ↦ (hea t).trans (hc t)
  have eb := fun t ↦ (heb t).trans (hc t)
  obtain ⟨KP,hK,hKa,hKb,hKY⟩ := held_compact hY ea eb
  obtain ⟨B,hB⟩ := held_jet (cobordismFixedBoundary_fullAmbientInclusion D) hY ea eb ha hb hBa hBb
  have hclose : ∀ η : ℝ, 0 < η → ∀ᶠ τ in atTop, ∀ z ∈ S₀, |z.1 - (0:ℝ)| ≤ 1 →
      dist (stripMap (Y τ) z) (γ chordStart) ≤ η := by
    simpa only [sub_zero] using held_neck_close hY ea eb
  have hsm := StripGluing.eventually_contMDiffOn_chartPreglue C.chart C.center_mem C.center_zero
    (ha.mono (fun _ h ↦ h.2)) (hb.mono (fun _ h ↦ h.2))
    (tendsto_stripMap_atTop_of_face a ea) (tendsto_stripMap_atBot_of_face b eb)
  refine ⟨KP,B,hK,hKa,hKb,fun t ↦ congrArg sphereCoords (ea t),
    fun t ↦ congrArg sphereCoords (eb t),?_,?_⟩
  · simpa only [sub_zero] using sphereCoords_close (Y := Y) (fun _ ↦ 0) (γ chordStart) hclose
  filter_upwards [hKY,hB,hsm,held_exterior hY] with τ hk hj hs he
  have hSY : ContMDiffOn 𝓘(ℝ,Point) (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ)
        (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D)) ∞ (stripMap (Y τ)) S₀ :=
    (hs.mono (show S₀ ⊆ (univ : Set ℝ) ×ˢ Width from
      fun z hz ↦ ⟨mem_univ z.1,hz⟩)).congr he.1
  refine ⟨hk,hSY,hj,⟨fun q hq ↦ ?_,fun q hq ↦ ?_,fun i ↦ ?_⟩,?_⟩
  · change sphereCoords (Y τ q) =
      sphereCoords (a (lengthShift (2*τ/2-0) q.1,q.2))
    have hq' : q.1 ≤ stripParameter (-1) :=
      Subtype.coe_le_coe.mp (by simpa only [zero_sub] using hq)
    rw [show 2*τ/2-0 = τ by ring,he.2.1 q hq']
  · change sphereCoords (Y τ q) =
      sphereCoords (b (lengthShift (-(2*τ/2)-0) q.1,q.2))
    have hq' : stripParameter 1 ≤ q.1 :=
      Subtype.coe_le_coe.mp (by simpa only [zero_add] using hq)
    rw [show -(2*τ/2)-0 = -τ by ring,he.2.2 q hq']
  · exact (raw_sphereCoordsC_smooth _ hSY i).congr fun z _ ↦ raw_stripMap_sphereCoordsC _ i z
  · intro i z hz
    rw [fderivWithin_congr' (fun w _ ↦ raw_stripMap_sphereCoordsC (Y τ) i w) hz]
    exact (norm_fderivWithin_raw_sphereCoordsC_le _ hSY i hz).trans
      (mul_le_mul (norm_sphereProj_le i) ((hj z hz).trans (le_max_left _ _)) (norm_nonneg _)
        (sphereProjBound_nonneg D))

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_moving_cut_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms held_moving_cut_inputs


/-- Literal compact physical jet and one fixed-anchor raw matrix family.
Keep the same transports and complete outer faces. In particular there
is no choice of a tube in this producer: use the selected restoration's
own readout once, downstream. -/
theorem held_moving_rawPhysicalJets
    (hY : HeldCut C a b Y)
    (hH : ∀ t x, P.hamiltonian (t,x) = 0)
    (hea : ∀ t, a (chordFinish,t) = γ t)
    (heb : ∀ t, b (chordStart,t) = γ t)
    (ha : ContMDiffOn 𝓘(ℝ,Point) (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ)
        (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D)) ∞ (stripMap a) S₀)
    (hb : ContMDiffOn 𝓘(ℝ,Point) (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ)
        (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D)) ∞ (stripMap b) S₀)
    {Ba Bb : ℝ}
    (hBa : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ (cobordismFixedBoundary_fullAmbientInclusion D) (stripMap a w)) S₀ z‖ ≤ Ba)
    (hBb : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ (cobordismFixedBoundary_fullAmbientInclusion D) (stripMap b w)) S₀ z‖ ≤ Bb)
    (Ta : ∀ d, SphereStripTransport (stripSphereCoordinate (sphereCoordsC a) d))
    (Tb : ∀ d, SphereStripTransport (stripSphereCoordinate (sphereCoordsC b) d))
    (hTa : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC a) d) (Ta d).matrix)
    (hTb : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC b) d) (Tb d).matrix) :
    ∃ (JP : Set (((ℂ × (Vec3 × Vec3)) × (D → Vec3)) × (Point →L[ℝ] ((ℂ × (Vec3 × Vec3)) × (D → Vec3))))) (BM : ℝ) (m : ℝ → C(Square, (Bool ⊕ D) → M₃)),
      IsCompact JP ∧ 0 ≤ BM ∧
      (∀ᶠ τ in atTop, ∀ z ∈ S₀, ((cobordismFixedBoundary_fullAmbientInclusion D) (stripMap (Y τ) z),
        fderivWithin ℝ (fun w ↦ (cobordismFixedBoundary_fullAmbientInclusion D) (stripMap (Y τ) w)) S₀ z) ∈ JP) ∧
      (∀ᶠ τ in atTop, (∀ q, m τ q ∈ rotationFamilies (Bool ⊕ D)) ∧
        (∀ q d, m τ q d *ᵥ rawPt (sphereCoords (γ chordStart) d) =
          rawPt (sphereCoords (Y τ q) d)) ∧
        ContDiffOn ℝ ∞ (stripMap (m τ)) S₀ ∧
        ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap (m τ)) S₀ z‖ ≤ BM) ∧
      ∀ᶠ τ in atTop, RawLaws Ta Tb (sphereCoords (γ chordStart))
        (fun r ↦ sphereCoordsC (Y r)) τ (m τ) ∧
        ContMDiffOn 𝓘(ℝ,Point) (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ)
        (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D)) ∞ (stripMap (Y τ)) S₀ ∧
        ∀ t, Y τ (chordStart,t) = a (chordStart,t) ∧
          Y τ (chordFinish,t) = b (chordFinish,t) := by
  classical
  obtain ⟨KP,B,hK,_,_,ea,eb,hcl,hYB⟩ := held_moving_cut_inputs hY hH hea heb ha hb hBa hBb
  let JP : Set (((ℂ × (Vec3 × Vec3)) × (D → Vec3)) × (Point →L[ℝ] ((ℂ × (Vec3 × Vec3)) × (D → Vec3)))) :=
    ((cobordismFixedBoundary_fullAmbientInclusion D) '' KP) ×ˢ closedBall (0 : Point →L[ℝ] ((ℂ × (Vec3 × Vec3)) × (D → Vec3))) (max B 0)
  have hJP : IsCompact JP := by
    let _ : FiniteDimensional ℝ (Point →L[ℝ] ((ℂ × (Vec3 × Vec3)) × (D → Vec3))) := ContinuousLinearMap.finiteDimensional
    exact (hK.image ((cobordismFixedBoundary_fullAmbientInclusion D)).contMDiff.continuous).prod (isCompact_closedBall _ _)
  have hπ := sphereProjBound_nonneg D
  obtain ⟨BM,hBM,hM⟩ := exists_centered_raw_family hTa hTb
    (sphereCoordsC_coordinate_smooth a ha) (sphereCoordsC_coordinate_smooth b hb)
    (Ba := sphereProjBound D * max Ba 0) (Bb := sphereProjBound D * max Bb 0)
    (fun i z hz ↦ (norm_fderivWithin_raw_sphereCoordsC_le a ha i hz).trans
      (mul_le_mul (norm_sphereProj_le i) ((hBa z hz).trans (le_max_left _ _)) (norm_nonneg _) hπ))
    (fun i z hz ↦ (norm_fderivWithin_raw_sphereCoordsC_le b hb i hz).trans
      (mul_le_mul (norm_sphereProj_le i) ((hBb z hz).trans (le_max_left _ _)) (norm_nonneg _) hπ))
    (c := sphereCoords (γ chordStart)) ea eb (fun r ↦ sphereCoordsC (Y r)) (hYB.mono fun _ h ↦ h.2.2.2.1) hcl
    (B := sphereProjBound D * max B 0) (hYB.mono fun _ h ↦ h.2.2.2.2)
  obtain ⟨T,hT⟩ := eventually_atTop.mp hM
  let m : ℝ → C(Square, (Bool ⊕ D) → M₃) := fun τ ↦ if ht : T ≤ τ then (hT τ ht).choose else 0
  have hm (τ : ℝ) (ht : T ≤ τ) :
      RawLaws Ta Tb (sphereCoords (γ chordStart)) (fun r ↦ sphereCoordsC (Y r)) τ (m τ) ∧
      ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap (m τ)) S₀ z‖ ≤ BM := by
    simp only [m,dite_eq_left ht]
    exact (hT τ ht).choose_spec
  refine ⟨JP,BM,m,hJP,hBM,?_,?_,?_⟩
  · filter_upwards [hYB] with τ hτ
    intro z hz
    exact ⟨⟨_,hτ.1 (stripParameter z.1,chordParameter z.2),rfl⟩,
      mem_closedBall_zero_iff.mpr ((hτ.2.2.1 z hz).trans (le_max_left _ _))⟩
  · filter_upwards [eventually_ge_atTop T] with τ ht
    obtain ⟨r,hr⟩ := hm τ ht
    exact ⟨fun q d ↦ r.orthogonal q d,r.carries,r.smooth,hr⟩
  · filter_upwards [eventually_ge_atTop T,hYB,held_exterior hY] with τ ht hτ he
    refine ⟨(hm τ ht).1,hτ.2.1,fun t ↦ ⟨?_,?_⟩⟩
    · have hstart : chordStart ≤ stripParameter (-1) := (stripParameter (-1)).property.1
      rw [he.2.1 (chordStart,t) hstart]
      simp only [JainFirst.Native.BlockG2.lengthShift_start]
    · have hfinish : stripParameter 1 ≤ chordFinish := (stripParameter 1).property.2
      rw [he.2.2 (chordFinish,t) hfinish]
      simp only [JainFirst.Native.BlockG2.lengthShift_finish]

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_moving_rawPhysicalJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms held_moving_rawPhysicalJets

end Moving

end JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition

/-!
Extract ONLY the genuine two labelled rail laws for the original held cut.
The actual moving lower graph and upper t=1 rail are kept. No residual,
frame, coefficient, inverse or numerical estimate is constructed.
UNCOMPILED, one exact guard UNRUN; pinned 9f96d2d7.
-/


open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Private.OriginalCompositionHeldBothRails

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 4500000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Buffer" => (Set.prod (Set.Icc (-2 : ℝ) 2) (Set.Icc (0 : ℝ) 1))
local notation "Λ" => JainFirst.Analysis.HilbertParameters

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "DartR" => RemainingDart edge
local notation "Target" => (CobordismFixedBoundaryAmbient (DartR → UnitSphere))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel DartR))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (DartR → Vec3))
local notation "incl" => (cobordismFixedBoundary_fullAmbientInclusion DartR)

local instance compositionTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance compositionTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : JainFirst.Analysis.HilbertParameters)
  (forward : Bool)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "Track" =>
  JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a

local notation "RoundTrack" => lowerTrack G edge hRef Up hUp WB a forward

private theorem inner_chartPreglue_mem
    {B M : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace M]
    (ψ : OpenPartialHomeomorph M B) (L : Set M) (Q : Submodule ℝ B) (hQ : ψ.IsImage L Q)
    (u v : Point → M) {T s t : ℝ} (hL : -1 < s) (hR : s < 1)
    (hu : u ((s,t) + (T,0)) ∈ ψ.source) (hv : v ((s,t) - (T,0)) ∈ ψ.source)
    (hLu : u ((s,t) + (T,0)) ∈ L) (hLv : v ((s,t) - (T,0)) ∈ L)
    (hxy : TauCeti.Floer.preglue (fun _ ↦ (0 : B)) (ψ ∘ u) (ψ ∘ v) T (s,t) ∈ ψ.target) :
    JainFirst.StripGluing.chartPreglue ψ u v T (s,t) ∈ L := by
  let U := ψ (u ((s,t) + (T,0)))
  let V := ψ (v ((s,t) - (T,0)))
  have hU : U ∈ Q := (hQ hu).2 hLu
  have hV : V ∈ Q := (hQ hv).2 hLv
  have hValue : TauCeti.Floer.preglue (fun _ ↦ (0 : B)) (ψ ∘ u) (ψ ∘ v) T (s,t) =
      TauCeti.Floer.pregluingCutoff s • U + TauCeti.Floer.pregluingCutoff (-s) • V := by
    simpa only [sub_zero, Function.comp_apply] using
      TauCeti.Floer.preglue_sub (fun _ : ℝ ↦ (0 : B)) (ψ ∘ u) (ψ ∘ v) T (s,t)
  have hp' : TauCeti.Floer.preglue (fun _ ↦ (0 : B)) (ψ ∘ u) (ψ ∘ v) T (s,t) ∈ Q := by
    rw [hValue]
    exact Q.add_mem (Q.smul_mem _ hU) (Q.smul_mem _ hV)
  rw [JainFirst.StripGluing.chartPreglue, ite_eq_right (not_le.mpr hL), ite_eq_right (not_le.mpr hR)]
  exact (hQ (ψ.map_target hxy)).1 (by rwa [ψ.right_inv hxy])

theorem eventually_heldComposition_both_original_rails
    (Kplus : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hR WB s a Datum forward)
    (Kminus : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hR WB s a Datum (!forward))
    (bplus bminus : Λ)
    (g : HamiltonianChord Datum (Track forward chordFinish) ((upperBrane edge hR s).support))
    {uOut : HamiltonianChord Datum (Track forward chordStart) ((upperBrane edge hR s).support)}
    {uIn : HamiltonianChord Datum (Track (!forward) chordFinish) ((upperBrane edge hR s).support)}
    (u₁ : ContinuationStrip (Kplus.family.data bplus) (Track forward) (fun _ ↦ ((upperBrane edge hR s).support))
      g.val uOut.val)
    (u₂ : ContinuationStrip (Kminus.family.data bminus) (Track (!forward)) (fun _ ↦ ((upperBrane edge hR s).support))
      uIn.val g.val)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (ψ : PartialDiffeomorph Model 𝓘(ℝ, B) Target B ∞)
    (hψmem : g.val chordStart ∈ ψ.source) (hψzero : ψ (g.val chordStart) = 0)
    (Q₀ Q₁ : Submodule ℝ B)
    (hψ₀ : ψ.toOpenPartialHomeomorph.IsImage (Track forward chordFinish) Q₀)
    (hψ₁ : ψ.toOpenPartialHomeomorph.IsImage ((upperBrane edge hR s).support) Q₁)
    (P : ℝ → C(Square, Target))
    (hLiteral : ∀ᶠ T : ℝ in atTop,
      EqOn (stripMap (P T))
        (JainFirst.StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
          (stripMap u₁.map) (stripMap u₂.map) T) JainFirst.Floer.closedStrip ∧
      ∀ t, P T (chordStart,t) = uOut.val t ∧ P T (chordFinish,t) = uIn.val t) :
    ∀ᶠ T : ℝ in atTop,
      (∀ q, P T (q,chordStart) ∈ RoundTrack T q) ∧
      (∀ q, P T (q,chordFinish) ∈ ((upperBrane edge hR s).support)) := by
  have hg (t : ChordInterval) : g.val t = g.val chordStart :=
    Native.Gluing.chord_constant_of_zeroHamiltonian Datum
      (retainedData_hamiltonian_zero hQ W s p b) g t
  have hLimL := tendsto_stripMap_atTop_of_face u₁.map (fun t ↦ (u₁.atInput t).trans (hg t))
  have hLimR := tendsto_stripMap_atBot_of_face u₂.map (fun t ↦ (u₂.atOutput t).trans (hg t))
  have hBuf := JainFirst.StripGluing.eventually_commonChart_preglue_mem_target
    ψ.toOpenPartialHomeomorph hψmem hψzero hLimL hLimR
  have swap {α : Type} (t : Bool) (x y : α) :
      (if !t then x else y) = (if t then y else x) := by
    cases t <;> rfl
  have hEndsLow : Track (!forward) chordFinish = Track forward chordStart :=
    (Kminus.lower_positive_collar chordFinish (Or.inl rfl)).trans
      ((swap forward _ _).trans (Kplus.lower_negative_collar chordStart (Or.inl rfl)).symm)
  have hMiddleLow : Track (!forward) chordStart = Track forward chordFinish :=
    (Kminus.lower_negative_collar chordStart (Or.inl rfl)).trans
      ((swap forward _ _).trans (Kplus.lower_positive_collar chordFinish (Or.inl rfl)).symm)
  filter_upwards [hLiteral, hBuf, eventually_ge_atTop (3 : ℝ)] with T hP hb hT
  obtain ⟨hEq, hEnds⟩ := hP
  have hL (z : Point) (hz : z ∈ JainFirst.Floer.closedStrip) (h : z.1 ≤ -1) :
      stripMap (P T) z = stripMap u₁.map (z+(T,0)) :=
    (hEq hz).trans (JainFirst.StripGluing.chartPreglue_left _ _ _ h)
  have hRightTail (z : Point) (hz : z ∈ JainFirst.Floer.closedStrip) (h : 1 ≤ z.1) :
      stripMap (P T) z = stripMap u₂.map (z-(T,0)) :=
    (hEq hz).trans (JainFirst.StripGluing.chartPreglue_right _ _ _ h)
  have hRail (r t : ℝ) (ht : t = 0 ∨ t = 1) :
      stripMap (P T) (r,t) ∈
        (if t = 0 then RoundTrack T (stripParameter r) else ((upperBrane edge hR s).support)) := by
    rcases ht with ht | ht <;> subst t
    · have hz : (r,0) ∈ JainFirst.Floer.closedStrip := ⟨le_rfl, zero_le_one⟩
      rw [ite_eq_left rfl]
      by_cases hl : r ≤ -1
      · rw [hL _ hz hl, lowerTrack_left G edge hRef Up hUp WB a forward (by linarith : r ≤ T)]
        simpa only [Prod.mk_add_mk, add_zero, ← stripMap_lower] using u₁.atLower (stripParameter (r+T))
      by_cases hr : 1 ≤ r
      · rw [hRightTail _ hz hr, lowerTrack_right G edge hRef Up hUp WB a forward (by linarith : 1-T ≤ r)]
        simpa only [Prod.mk_sub_mk, sub_zero, ← stripMap_lower] using u₂.atLower (stripParameter (r-T))
      have hm : r ∈ Icc (1-T) T := ⟨by linarith, by linarith⟩
      have hzB : (r,0) ∈ Buffer := ⟨⟨by linarith, by linarith⟩, hz⟩
      rw [hEq hz, lowerTrack_middle G edge hRef Up hUp WB a forward hm]
      refine inner_chartPreglue_mem ψ.toOpenPartialHomeomorph _ Q₀ hψ₀ _ _
        (lt_of_not_ge hl) (lt_of_not_ge hr) (hb _ hzB).1 (hb _ hzB).2.1 ?_ ?_ (hb _ hzB).2.2
      · have h := u₁.atLower (stripParameter (r+T))
        rw [Kplus.lower_positive_collar (stripParameter (r+T)) (Or.inr ⟨_, by linarith, rfl⟩),
          ← Kplus.lower_positive_collar chordFinish (Or.inl rfl)] at h
        simpa only [Prod.mk_add_mk, add_zero, ← stripMap_lower] using h
      · have h := u₂.atLower (stripParameter (r-T))
        rw [Kminus.lower_negative_collar (stripParameter (r-T)) (Or.inr ⟨_, by linarith, rfl⟩),
          ← Kminus.lower_negative_collar chordStart (Or.inl rfl), hMiddleLow] at h
        simpa only [Prod.mk_sub_mk, sub_zero, ← stripMap_lower] using h
    · have hz : (r,1) ∈ JainFirst.Floer.closedStrip := ⟨zero_le_one, le_rfl⟩
      rw [ite_eq_right (by norm_num : (1 : ℝ) ≠ 0)]
      by_cases hl : r ≤ -1
      · rw [hL _ hz hl]
        simpa only [Prod.mk_add_mk, add_zero, ← stripMap_upper] using u₁.atUpper (stripParameter (r+T))
      by_cases hr : 1 ≤ r
      · rw [hRightTail _ hz hr]
        simpa only [Prod.mk_sub_mk, sub_zero, ← stripMap_upper] using u₂.atUpper (stripParameter (r-T))
      have hzB : (r,1) ∈ Buffer := ⟨⟨by linarith, by linarith⟩, hz⟩
      rw [hEq hz]
      refine inner_chartPreglue_mem ψ.toOpenPartialHomeomorph _ Q₁ hψ₁ _ _
        (lt_of_not_ge hl) (lt_of_not_ge hr) (hb _ hzB).1 (hb _ hzB).2.1 ?_ ?_ (hb _ hzB).2.2
      · simpa only [Prod.mk_add_mk, add_zero, ← stripMap_upper] using u₁.atUpper (stripParameter (r+T))
      · simpa only [Prod.mk_sub_mk, sub_zero, ← stripMap_upper] using u₂.atUpper (stripParameter (r-T))
  constructor
  · intro q
    rcases chordInterval_cases q with h | h | ⟨r,h⟩
    · rw [h, (hEnds chordStart).1, lowerTrack_chordStart]
      exact uOut.property.1
    · rw [h, (hEnds chordStart).2, lowerTrack_chordFinish, ← hEndsLow]
      exact uIn.property.1
    · rw [h, ← stripMap_lower]
      have hr0 := hRail r 0 (Or.inl rfl)
      rw [ite_eq_left (rfl : (0 : ℝ) = 0)] at hr0
      exact hr0
  · intro q
    rcases chordInterval_cases q with h | h | ⟨r,h⟩
    · rw [h, (hEnds chordFinish).1]
      exact uOut.property.2.1
    · rw [h, (hEnds chordFinish).2]
      exact uIn.property.2.1
    · rw [h, ← stripMap_upper]
      simpa only [ite_eq_right (by norm_num : (1 : ℝ) ≠ 0)] using hRail r 1 (Or.inr rfl)

end JainFirst.Private.OriginalCompositionHeldBothRails

/-- info: 'JainFirst.Private.OriginalCompositionHeldBothRails.eventually_heldComposition_both_original_rails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalCompositionHeldBothRails.eventually_heldComposition_both_original_rails

/-!
INTEGRATION PART ONLY, after exact V253P fb243adb... and the public-only
both-rail leaf 8bc911b9.... No fictitious private module import.
All references to HeldCut/held_exterior use the SAME V253 Y/C/a/b data.
UNCOMPILED; one exact guard UNRUN. No native residual proof here.
-/


open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Private.OriginalCompositionV253BothRails

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
open JainFirst.Private.OriginalCompositionHeldBothRails

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 4500000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Buffer" => (Set.prod (Set.Icc (-2 : ℝ) 2) (Set.Icc (0 : ℝ) 1))
local notation "Λ" => JainFirst.Analysis.HilbertParameters

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "DartR" => RemainingDart edge
local notation "Target" => (CobordismFixedBoundaryAmbient (DartR → UnitSphere))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel DartR))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (DartR → Vec3))
local notation "incl" => (cobordismFixedBoundary_fullAmbientInclusion DartR)

local instance compositionTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance compositionTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : JainFirst.Analysis.HilbertParameters)
  (forward : Bool)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "Track" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a

local notation "RoundTrack" => lowerTrack G edge hRef Up hUp WB a forward

/-- Actual V253 HeldCut supplies both original hPre rail clauses, including
compactified endpoints. The extra two clauses expose incidence in the SAME
original gauge-image BraneData with their literal carriers and embeddings.
No cstar is set to zero: these tracks are independent of that parameter. -/
theorem heldCut_both_hPre_rails_and_full_original_branedata
    (Kplus : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hR WB s a Datum forward)
    (Kminus : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hR WB s a Datum (!forward))
    (bplus bminus : Λ)
    (g : HamiltonianChord Datum (Track forward chordFinish) ((upperBrane edge hR s).support))
    {uOut : HamiltonianChord Datum (Track forward chordStart) ((upperBrane edge hR s).support)}
    {uIn : HamiltonianChord Datum (Track (!forward) chordFinish) ((upperBrane edge hR s).support)}
    (u₁ : ContinuationStrip (Kplus.family.data bplus) (Track forward) (fun _ ↦ ((upperBrane edge hR s).support))
      g.val uOut.val)
    (u₂ : ContinuationStrip (Kminus.family.data bminus) (Track (!forward)) (fun _ ↦ ((upperBrane edge hR s).support))
      uIn.val g.val)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (C : ChordFlowCoordinates Datum (Track forward chordFinish) ((upperBrane edge hR s).support) g.val B)
    (Y : ℝ → C(Square, Target))
    (hY : HeldCut C u₁.map u₂.map Y) :
    ∀ᶠ T : ℝ in atTop,
      (∀ q, Y T (q,chordStart) ∈ RoundTrack T q) ∧
      (∀ q, Y T (q,chordFinish) ∈ ((upperBrane edge hR s).support)) ∧
      (∀ q, Y T (q,chordStart) ∈
        ((cobordismFixedBoundary_embeddingBrane
          (lowerEmbedding G φ edge (originalHeightData hRef Up hUp a (∅, false))
            (profile_smooth WB forward 0 chordStart))).continuationGaugeImage
              ((relativeContinuationTubeGauge WB forward 0 T).action (q,chordStart))).support) ∧
      ∀ q, Y T (q,chordFinish) ∈
        ((cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)).continuationGaugeImage
            ((relativeContinuationTubeGauge WB forward 0 T).action (q,chordFinish))).support := by
  have hH := retainedData_hamiltonian_zero hQ W s p b
  have hFlow : C.flow 1 ⁻¹' ((upperBrane edge hR s).support) = ((upperBrane edge hR s).support) := by
    ext x
    change C.flow 1 x ∈ ((upperBrane edge hR s).support) ↔ x ∈ ((upperBrane edge hR s).support)
    rw [C.hamiltonian_flow.eq_id_of_zero Datum hH
      (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) x]
  have hUpper : C.chart.toOpenPartialHomeomorph.IsImage ((upperBrane edge hR s).support) C.upperPlane := by
    simpa only [hFlow] using C.upper_image
  have hLiteral : ∀ᶠ T : ℝ in atTop,
      EqOn (stripMap (Y T))
        (JainFirst.StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph
          (stripMap u₁.map) (stripMap u₂.map) T) JainFirst.Floer.closedStrip ∧
      ∀ t, Y T (chordStart,t) = uOut.val t ∧
        Y T (chordFinish,t) = uIn.val t := by
    filter_upwards [held_exterior hY] with T he
    refine ⟨he.1, fun t ↦ ⟨?_, ?_⟩⟩
    · have hs : chordStart ≤ stripParameter (-1) := (stripParameter (-1)).property.1
      rw [he.2.1 (chordStart,t) hs, JainFirst.Native.BlockG2.lengthShift_start]
      exact u₁.atOutput t
    · have hs : stripParameter 1 ≤ chordFinish := (stripParameter 1).property.2
      rw [he.2.2 (chordFinish,t) hs, JainFirst.Native.BlockG2.lengthShift_finish]
      exact u₂.atInput t
  have hRails := eventually_heldComposition_both_original_rails
    hQ W s p b forward Kplus Kminus bplus bminus g u₁ u₂
    C.chart C.center_mem C.center_zero C.lowerPlane C.upperPlane
    C.lower_image hUpper Y hLiteral
  filter_upwards [hRails] with T hr
  refine ⟨hr.1, hr.2, ?_, ?_⟩
  · intro q
    rw [retainedReferenceLowerGauge_eq_actualLower]
    change Y T (q,chordStart) ∈
      (lowerSlice G φ edge hRef Up hUp WB a forward T q).support
    rw [← lowerTrack_eq_support G φ edge hRef Up hUp WB a forward T q]
    exact hr.1 q
  · intro q
    rw [retainedReferenceUpperGauge_eq_actualUpper]
    exact hr.2 q

end JainFirst.Private.OriginalCompositionV253BothRails

/-- info: 'JainFirst.Private.OriginalCompositionV253BothRails.heldCut_both_hPre_rails_and_full_original_branedata' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalCompositionV253BothRails.heldCut_both_hPre_rails_and_full_original_branedata



open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition

open JainFirst.Floer JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => JainFirst.Analysis.HilbertParameters

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {A : StripData form} {O K : Set M}
  {Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K}
  {bplus bminus : Λ}
  {lo₁ hi₁ lo₂ hi₂ : ChordInterval → Set M}
  {input output γ : C(ChordInterval,M)}

/-- The two actual germs at the outer tails, on the original open strip.
The coefficient comparison is exact on the indicated tails, not a limit
as the neck grows. -/
theorem chartPreglue_nativeResidual_exterior
    (u : ContinuationStrip (Kplus.data bplus) lo₁ hi₁ γ output)
    (v : ContinuationStrip (Kminus.data bminus) lo₂ hi₂ input γ)
    (ψ : OpenPartialHomeomorph M V) {T : ℝ} (hT : 1 ≤ T) (c : Λ × Λ)
    (m : C(Square,M))
    (hcut : ∀ w ∈ Floer.closedStrip, stripMap m w =
      StripGluing.chartPreglue ψ (stripMap u.map) (stripMap v.map) T w)
    (z : Point) (hz : z ∈ Floer.openStrip) (hout : z.1 ∉ Icc (-T) (T+1)) :
    continuationNativeResidual (translatedData Kplus Kminus bplus bminus T c) m z = 0 := by
  have hopen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have htail := translatedData_exact_tails Kplus Kminus bplus bminus
    (show 0 ≤ T by linarith) c
  rcases lt_or_ge z.1 (-T) with hleft | hleft
  · have hlt : z.1 < -1 := by linarith
    have hg : stripMap m =ᶠ[𝓝 z] stripMap (compactStripShift T u.map) := by
      filter_upwards [hopen.mem_nhds hz,
        continuous_fst.continuousAt.eventually_lt continuousAt_const hlt] with w hw hw'
      rw [hcut w (Ioo_subset_Icc_self hw),StripGluing.chartPreglue_left _ _ _ hw'.le,
        stripMap_compactStripShift]
      exact congrArg (stripMap u.map) (Prod.ext rfl (add_zero w.2))
    have hs : z.1 ∈ Iic (-T) ∪ Ici (T+1) := Or.inl (mem_Iic.mpr hleft.le)
    have hu : z.1 + T ∈ Iic (0 : ℝ) := mem_Iic.mpr (by linarith)
    exact (continuationNativeResidual_eq_of_germ
      (translatedData Kplus Kminus bplus bminus T c) m _ hg).trans
      ((continuationNativeResidual_eq_of_exact htail (compactStripShift T u.map) (z := z) hs).trans
        (u.compactStripShift_equation_onEnd (Kplus.exact_negative bplus) T z hz hu))
  · have hright : T+1 < z.1 := lt_of_not_ge fun h ↦ hout ⟨hleft,h⟩
    have hlt : 1 < z.1 := by linarith
    have hg : stripMap m =ᶠ[𝓝 z] stripMap (compactStripShift (-T) v.map) := by
      filter_upwards [hopen.mem_nhds hz,
        continuousAt_const.eventually_lt continuous_fst.continuousAt hlt] with w hw hw'
      rw [hcut w (Ioo_subset_Icc_self hw),StripGluing.chartPreglue_right _ _ _ hw'.le,
        stripMap_compactStripShift]
      exact congrArg (stripMap v.map) (Prod.ext (sub_eq_add_neg w.1 T) (sub_zero w.2))
    have hs : z.1 ∈ Iic (-T) ∪ Ici (T+1) := Or.inr (mem_Ici.mpr hright.le)
    have hv : z.1 + -T ∈ Ici (1 : ℝ) := mem_Ici.mpr (by linarith)
    exact (continuationNativeResidual_eq_of_germ
      (translatedData Kplus Kminus bplus bminus T c) m _ hg).trans
      ((continuationNativeResidual_eq_of_exact htail (compactStripShift (-T) v.map) (z := z) hs).trans
        (v.compactStripShift_equation_onEnd (Kminus.exact_positive bminus) (-T) z hz hv))

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.chartPreglue_nativeResidual_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartPreglue_nativeResidual_exterior

/-- Direct exterior-support conjunct of the selected restoration. The
formula is the expanded HeldCut for this very family Y, with the same
matched chord, component maps and exterior shifts as the frame input. -/
theorem held_physical_nativeResidual_exterior {L₀ L₁ : Set M}
    (C : ChordFlowCoordinates A L₀ L₁ γ V)
    (u : ContinuationStrip (Kplus.data bplus) lo₁ hi₁ γ output)
    (v : ContinuationStrip (Kminus.data bminus) lo₂ hi₂ input γ)
    (c : Λ × Λ) (Y : ℝ → C(Square,M))
    (hY : ∀ᶠ T in atTop, ∀ p : Square, Y T p = compactifyStrip
      (StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph (stripMap u.map) (stripMap v.map) T)
      (compactStripShift T u.map) (compactStripShift (-T) v.map) p) :
    ∀ᶠ T in atTop, ∀ z ∈ Floer.openStrip, z.1 ∉ Icc (-T) (T+1) →
      continuationNativeResidual (translatedData Kplus Kminus bplus bminus T c) (Y T) z = 0 := by
  filter_upwards [hY,eventually_ge_atTop (1 : ℝ)] with T hcut hT
  refine chartPreglue_nativeResidual_exterior u v C.chart.toOpenPartialHomeomorph hT c (Y T) ?_
  intro w hw
  exact (hcut (stripParameter w.1,chordParameter w.2)).trans
    (compactifyStrip_stripParameter _ _ _ hw)

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_physical_nativeResidual_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms held_physical_nativeResidual_exterior

end JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition

/-!
Private integration suffix A. This is appended to the combined V253,
both-rail and V254 public-input source, not independently imported.
The original prescribed chart and the given family Y are parameters.
The cutoff and equation are not changed; the original maps supply their fixed transports.
-/

open Filter Function Manifold Matrix Metric Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Private.OriginalCompositionHeldSingleRestoration

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Unconditional.ContinuationEquationContinuity
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Private.OriginalCompositionV253BothRails

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 14000000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Λ" => HilbertParameters

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "DartR" => RemainingDart edge
local notation "Target" => (CobordismFixedBoundaryAmbient (DartR → UnitSphere))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel DartR))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (DartR → Vec3))
local notation "J" => (Bool ⊕ DartR)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Clock" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R2 × R2)) × (DartR → R2))
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "F" => (Clock × (ℝ × (ℝ × Base)))
local notation "incl" => (cobordismFixedBoundary_fullAmbientInclusion DartR)

local instance compositionTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance compositionTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  (forward : Bool)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "Track" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a

local notation "RoundTrack" => lowerTrack G edge hRef Up hUp WB a forward
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)

/-- A single held family in the actual selected chart supplies the whole
compact physical jet and the raw spherical first jet, and satisfies all
six geometric inputs to the restoration at the original relative parameter.
The only estimates on the components used here come from their retained
rates. No estimate on a separately chosen comparison family enters. -/
theorem exists_original_literal_pair_whole_jets_and_native_rows
    {δ : ℝ}
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H
        ((NativeCylindricalAdmissible.bufferedWindow W).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H
        (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2)) δ)
    (Kplus : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hR WB s a Datum forward)
    (Kminus : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hR WB s a Datum (!forward))
    (bplus bminus : Λ) (c : Λ × Λ)
    (g : HamiltonianChord Datum (Track forward chordFinish) ((upperBrane edge hR s).support))
    {uOut : HamiltonianChord Datum (Track forward chordStart) ((upperBrane edge hR s).support)}
    {uIn : HamiltonianChord Datum (Track (!forward) chordFinish) ((upperBrane edge hR s).support)}
    (u₁ : ContinuationStrip (Kplus.family.data bplus) (Track forward) (fun _ ↦ ((upperBrane edge hR s).support))
      g.val uOut.val)
    (u₂ : ContinuationStrip (Kminus.family.data bminus) (Track (!forward)) (fun _ ↦ ((upperBrane edge hR s).support))
      uIn.val g.val)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (ψ : PartialDiffeomorph Model 𝓘(ℝ, B) Target B ∞)
    (hψmem : g.val chordStart ∈ ψ.source) (hψzero : ψ (g.val chordStart) = 0)
    (Q₀ Q₁ : Submodule ℝ B)
    (hψ₀ : ψ.toOpenPartialHomeomorph.IsImage (Track forward chordFinish) Q₀)
    (hψ₁ : ψ.toOpenPartialHomeomorph.IsImage ((upperBrane edge hR s).support) Q₁)
    (Y : ℝ → C(Square, Target))
    (hLiteral : ∀ᶠ T : ℝ in atTop,
      EqOn (stripMap (Y T))
        (JainFirst.StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
          (stripMap u₁.map) (stripMap u₂.map) T) JainFirst.Floer.closedStrip ∧
      ∀ t, Y T (chordStart,t) = uOut.val t ∧ Y T (chordFinish,t) = uIn.val t) :
    ∃ (Tu : ∀ d : J, SphereStripTransport (stripSphereCoordinate (sphereCoordsC u₁.map) d))
      (Tv : ∀ d : J, SphereStripTransport (stripSphereCoordinate (sphereCoordsC u₂.map) d))
      (m : ℝ → C(Square, J → M3)) (BM : ℝ)
      (JP : Set (Ambient × (Point →L[ℝ] Ambient))) (KP : Set Target),
      (∀ d, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC u₁.map) d)
        (Tu d).matrix) ∧
      (∀ d, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC u₂.map) d)
        (Tv d).matrix) ∧
      0 ≤ BM ∧ IsCompact JP ∧ IsCompact KP ∧
      (∀ᶠ τ in atTop, ∀ z ∈ JainFirst.Floer.closedStrip, (incl (stripMap (Y τ) z),
        fderivWithin ℝ (fun w ↦ incl (stripMap (Y τ) w)) JainFirst.Floer.closedStrip z) ∈ JP) ∧
      (∀ᶠ τ in atTop, (∀ q, m τ q ∈ rotationFamilies J) ∧
        (∀ q d, m τ q d *ᵥ rawPt (sphereCoords (g.val chordStart) d) =
          rawPt (sphereCoords (Y τ q) d)) ∧
        ContDiffOn ℝ ∞ (stripMap (m τ)) JainFirst.Floer.closedStrip ∧
        ∀ z ∈ JainFirst.Floer.closedStrip, ‖fderivWithin ℝ (stripMap (m τ)) JainFirst.Floer.closedStrip z‖ ≤ BM) ∧
      (∀ᶠ τ in atTop, RawLaws Tu Tv (sphereCoords (g.val chordStart))
        (fun r ↦ sphereCoordsC (Y r)) τ (m τ)) ∧
      ∀ᶠ T : ℝ in atTop,
        ContMDiffOn 𝓘(ℝ, Point) Model ∞ (stripMap (Y T)) JainFirst.Floer.closedStrip ∧
        (∀ q, Y T q ∈ KP) ∧
        (∀ q, Y T (q, chordStart) ∈ RoundTrack T q) ∧
        (∀ q, Y T (q, chordFinish) ∈ (upperBrane edge hR s).support) ∧
        (∀ t, Y T (chordStart,t) = uOut.val t ∧ Y T (chordFinish,t) = uIn.val t) ∧
        ∀ z ∈ openStrip, z.1 ∉ Icc (-T) (T+1) →
          continuationNativeResidual (translatedData Kplus.family Kminus.family bplus bminus T c) (Y T) z = 0 := by
  classical
  have hH := retainedData_hamiltonian_zero hQ W s p b
  let C := zeroHCoordinatesOfChart Datum hH g ψ hψmem hψzero Q₀ Q₁ hψ₀ hψ₁
  have hY : HeldCut C u₁.map u₂.map Y := by
    unfold HeldCut
    filter_upwards [hLiteral] with T ht
    rintro ⟨q,t⟩
    rcases JainFirst.Unconditional.ContinuationBreakingPreglue.chordInterval_cases q with
      rfl | rfl | ⟨r,rfl⟩
    · rw [compactifyStrip_start,compactStripShift_apply]
      change Y T (chordStart,t) =
        u₁.map (JainFirst.Native.BlockG2.lengthShift T chordStart,t)
      rw [JainFirst.Native.BlockG2.lengthShift_start]
      exact (ht.2 t).1.trans (u₁.atOutput t).symm
    · rw [compactifyStrip_finish,compactStripShift_apply]
      change Y T (chordFinish,t) =
        u₂.map (JainFirst.Native.BlockG2.lengthShift (-T) chordFinish,t)
      rw [JainFirst.Native.BlockG2.lengthShift_finish]
      exact (ht.2 t).2.trans (u₂.atInput t).symm
    · rw [compactifyStrip_finite]
      have hfinite := ht.1 (show (r,(t : ℝ)) ∈ JainFirst.Floer.closedStrip from t.property)
      change Y T (stripParameter r,chordParameter (t : ℝ)) =
        JainFirst.StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
          (stripMap u₁.map) (stripMap u₂.map) T (r,(t : ℝ)) at hfinite
      rw [show chordParameter (t : ℝ) = t from projIcc_val zero_le_one t] at hfinite
      exact hfinite
  have swap {α : Type} (t : Bool) (x y : α) :
      (if !t then x else y) = (if t then y else x) := by
    cases t <;> rfl
  have hMid : Track forward chordFinish = Track (!forward) chordStart :=
    (Kplus.lower_positive_collar chordFinish (Or.inl rfl)).trans
      ((swap forward _ _).symm.trans (Kminus.lower_negative_collar chordStart (Or.inl rfl)).symm)
  let g' : HamiltonianChord Datum (Track (!forward) chordStart) ((upperBrane edge hR s).support) :=
    ⟨g.val, hMid ▸ g.property.1, g.property.2.1, g.property.2.2.1, g.property.2.2.2⟩
  have hFull₁ := selectedContinuation_fullEndJets_of_retainedRates hQ W s p b
    outgoing incoming Kplus bplus (input := g) (output := uOut) u₁
  have hFull₂ := selectedContinuation_fullEndJets_of_retainedRates hQ W s p b
    outgoing incoming Kminus bminus (input := uIn) (output := g') u₂
  obtain ⟨BL, _, hBL⟩ :=
    global_firstJet_bound_of_continuationStripFullEndJets hFull₁ incl (incl).contMDiff
  obtain ⟨BR, _, hBR⟩ :=
    global_firstJet_bound_of_continuationStripFullEndJets hFull₂ incl (incl).contMDiff
  have hG (t : ChordInterval) : g.val t = g.val chordStart :=
    Native.Gluing.chord_constant_of_zeroHamiltonian Datum
      (retainedData_hamiltonian_zero hQ W s p b) g t
  have hTu (d : J) := exists_sphereStripTransport_certified
    (stripSphereCoordinate (sphereCoordsC u₁.map) d)
    (sphereCoordsC_coordinate_smooth u₁.map u₁.smooth d)
  have hTv (d : J) := exists_sphereStripTransport_certified
    (stripSphereCoordinate (sphereCoordsC u₂.map) d)
    (sphereCoordsC_coordinate_smooth u₂.map u₂.smooth d)
  choose Tu hTuC using hTu
  choose Tv hTvC using hTv
  obtain ⟨JP,BM,m,hJP,hBM,hPhysical,hRaw,hLaws⟩ :=
    held_moving_rawPhysicalJets hY hH u₁.atInput u₂.atOutput
      u₁.smooth u₂.smooth hBL hBR Tu Tv hTuC hTvC
  obtain ⟨KP,hKP,_,_,hKPval⟩ := held_compact hY
    (fun t ↦ (u₁.atInput t).trans (hG t))
    (fun t ↦ (u₂.atOutput t).trans (hG t))
  have hRails := heldCut_both_hPre_rails_and_full_original_branedata hQ W s p b forward
    Kplus Kminus bplus bminus g (uOut := uOut) (uIn := uIn) u₁ u₂ C Y hY
  have hExt := held_physical_nativeResidual_exterior
    (Kplus := Kplus.family) (Kminus := Kminus.family) (bplus := bplus) (bminus := bminus)
    C u₁ u₂ c Y hY
  refine ⟨Tu,Tv,m,BM,JP,KP,hTuC,hTvC,hBM,hJP,hKP,hPhysical,hRaw,
    hLaws.mono (fun _ h ↦ h.1),?_⟩
  filter_upwards [hLaws,hKPval,hRails,hExt] with T hl hpos hr he
  exact ⟨hl.2.1,hpos,hr.1,hr.2.1,fun t ↦
    ⟨((hl.2.2 t).1).trans (u₁.atOutput t),((hl.2.2 t).2).trans (u₂.atInput t)⟩,he⟩

/-- info: 'JainFirst.Private.OriginalCompositionHeldSingleRestoration.exists_original_literal_pair_whole_jets_and_native_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_original_literal_pair_whole_jets_and_native_rows

end JainFirst.Private.OriginalCompositionHeldSingleRestoration
