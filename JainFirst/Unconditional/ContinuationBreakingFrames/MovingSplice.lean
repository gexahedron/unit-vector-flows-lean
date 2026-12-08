module

public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingFrame
public import JainFirst.Native.GluingConstantStrip

/-!
# Spliced rotation fields of the moving preglues (roadmap R5)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`),
moving constructor `selectedMoving` (agent `cbf-m`).

* `exists_neckRotationFields_certified` (and its forgetful form `exists_neckRotationFields`): for ANY family of sphere-product maps `Y R` that are neck splices of two
  fixed pieces `a`, `b` (smooth, bounded raw first jet, ends at one point `c`), close to `c` on the
  window and with raw first jet bounded uniformly in `R`: certified transports `Ta`, `Tb` of the pieces
  and ONE constant `Cf`, chosen before `R`, and for all large `R` a rotation field of `Y R` (the
  lane's `splicedRotationField` with the identity rotation family) with strip derivative `≤ Cf`, equal
  off the window to the fixed transports times constant rotations (the retained frame, O3).
* `exists_negativeMovingRotationFields_certified` / `exists_positiveMovingRotationFields_certified`
  (with the `SphereStripCertifiedTails` certificates of the fixed transports; forgetful forms without
  `_certified`): the sphere part of the
  negative / positive preglue of a ZERO-Hamiltonian breaking on the edge-first ambient (the moving
  class), from bounded ambient first jets of the two pieces; `exists_negative_moving_map_bound` /
  `exists_positive_moving_map_bound`: the preglues' ambient first jet bound, uniform in `R`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.StageGluing.Frames.Transport (SpliceFixed rawPt
  uniqueDiffOn_closedStrip' exists_window_control)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "S₀" => Floer.closedStrip

/-! ## Generic neck rotation fields -/

/-- The identity rotation family (zero Hamiltonian: the chord flow is the identity). -/
def idRotationFamily (D : Type) : RotationFamily D where
  rot _ _ := 1
  mem _ _ := one_mem _
  smooth _ := contDiff_const

section Generic

variable {D : Type} [Fintype D]

/-- **Neck rotation fields with data fixed before `R`, with the certificates** of the fixed
transports (`SphereStripCertifiedTails`). -/
theorem exists_neckRotationFields_certified (a b : C(Square, D → UnitSphere)) (c : D → UnitSphere)
    (ha : ∀ d, ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap (stripSphereCoordinate a d)) S₀)
    (hb : ∀ d, ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap (stripSphereCoordinate b d)) S₀)
    {Ba Bb : ℝ}
    (hBa : ∀ d, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun z ↦ rawPt (stripMap (stripSphereCoordinate a d) z)) S₀ z‖ ≤ Ba)
    (hBb : ∀ d, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun z ↦ rawPt (stripMap (stripSphereCoordinate b d) z)) S₀ z‖ ≤ Bb)
    (hea : ∀ t, a (chordFinish, t) = c) (heb : ∀ t, b (chordStart, t) = c)
    (Y : ℝ → C(Square, D → UnitSphere)) (κ : ℝ → ℝ)
    (hN : ∀ᶠ R in atTop, NeckSplice (Y R) a b R (κ R))
    (hclose : ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop, ∀ z ∈ S₀, |z.1 - κ R| ≤ 1 →
      dist (stripMap (Y R) z) c ≤ η)
    {BY : ℝ} (hBY : ∀ᶠ R in atTop, ∀ d, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun z ↦ rawPt (stripMap (Y R) z d)) S₀ z‖ ≤ BY) :
    ∃ (Ta : ∀ d, SphereStripTransport (stripSphereCoordinate a d))
      (Tb : ∀ d, SphereStripTransport (stripSphereCoordinate b d)) (Cf : ℝ),
      (∀ d, SphereStripCertifiedTails (stripSphereCoordinate a d) (Ta d).matrix) ∧
      (∀ d, SphereStripCertifiedTails (stripSphereCoordinate b d) (Tb d).matrix) ∧
      ∀ᶠ R in atTop, ∃ RF : RotationField (Y R),
        (∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap RF.matrixMap) S₀ z‖ ≤ Cf) ∧
        (∃ La : D → M₃, (∀ d, La d ∈ SO₃) ∧ ∀ d, ∀ z ∈ S₀, z.1 ≤ κ R - 1 →
          RF.matrix d (stripParameter z.1, chordParameter z.2) =
            stripMap (Ta d).matrix (z.1 + (R / 2 - κ R), z.2) * La d) ∧
        (∃ Lb : D → M₃, (∀ d, Lb d ∈ SO₃) ∧ ∀ d, ∀ z ∈ S₀, κ R + 1 ≤ z.1 →
          RF.matrix d (stripParameter z.1, chordParameter z.2) =
            stripMap (Tb d).matrix (z.1 + (-(R / 2) - κ R), z.2) * Lb d) := by
  classical
  choose Ta hTaC using fun d ↦ exists_sphereStripTransport_certified _ (ha d)
  choose Tb hTbC using fun d ↦ exists_sphereStripTransport_certified _ (hb d)
  have hTaB (d : D) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ z ∈ S₀,
      ‖fderivWithin ℝ (stripMap (Ta d).matrix) S₀ z‖ ≤ C' := by
    obtain ⟨Cc, hCc, h⟩ := (hTaC d).exists_globalFirstJetBound (B := max Ba 0)
      (contMDiff_unitSphere_raw.comp_contMDiffOn (ha d)).contDiffOn (Ta d).smooth
      (le_max_right _ _) (fun z hz ↦ (hBa d z hz).trans (le_max_left _ _))
    exact ⟨Cc, hCc, h⟩
  have hTbB (d : D) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ z ∈ S₀,
      ‖fderivWithin ℝ (stripMap (Tb d).matrix) S₀ z‖ ≤ C' := by
    obtain ⟨Cc, hCc, h⟩ := (hTbC d).exists_globalFirstJetBound (B := max Bb 0)
      (contMDiff_unitSphere_raw.comp_contMDiffOn (hb d)).contDiffOn (Tb d).smooth
      (le_max_right _ _) (fun z hz ↦ (hBb d z hz).trans (le_max_left _ _))
    exact ⟨Cc, hCc, h⟩
  have hF (d : D) : SpliceFixed (Ta d) (Tb d) (c d) (unitOrtho (c d)) :=
    spliceFixed_of_ends (Ta d) (Tb d)
      (fun t ↦ by rw [stripSphereCoordinate_apply_eq, hea t])
      (fun t ↦ by rw [stripSphereCoordinate_apply_eq, heb t])
  let ρ := idRotationFamily D
  obtain ⟨Cspl, hCspl0, hCspl⟩ := exists_splicedRotationField_bound ρ hTaB hTbB hF
  choose η hη R₁ hW using fun d : D ↦ exists_window_control (hF d) one_pos
  have hclose' : ∀ᶠ R : ℝ in atTop, ∀ d, ∀ z ∈ S₀, |z.1 - κ R| ≤ 1 →
      dist (stripMap (Y R) z) c ≤ η d :=
    eventually_all.2 fun d ↦ hclose (η d) (hη d)
  have hR₁ : ∀ᶠ R : ℝ in atTop, ∀ d, R₁ d ≤ R / 2 :=
    eventually_all.2 fun d ↦ (eventually_ge_atTop (2 * R₁ d)).mono fun R hR ↦ by linarith
  refine ⟨Ta, Tb, Cspl * (max BY 0 + 1), hTaC, hTbC, ?_⟩
  filter_upwards [hN, hclose', hR₁, hBY] with R hNR hcl hR1 hBYR
  have hG (d : D) : (neckSpliceData hNR d).Good (Ta d) (Tb d) (c d) (unitOrtho (c d)) := by
    refine (hW d (neckSpliceData hNR d) ?_ ?_).1
    · rw [neckSpliceData_R]
      exact hR1 d
    · exact neckSpliceData_close hNR d (fun z hz hz1 ↦ hcl d z hz hz1)
  have hP : ∀ q d, rawPt (Y R q d) = ρ.rot d (q.2 : ℝ) *ᵥ rawPt (Y R q d) := fun q d ↦ by
    change rawPt (Y R q d) = (1 : M₃) *ᵥ rawPt (Y R q d)
    rw [Matrix.one_mulVec]
  refine ⟨splicedRotationField ρ hNR hF hG hP, fun z hz ↦ ?_,
    ⟨leftAlign ρ hNR hF hG, leftAlign_mem ρ hNR hF hG, fun d z hz hzl ↦ ?_⟩,
    ⟨rightAlign ρ hNR hF hG, rightAlign_mem ρ hNR hF hG, fun d z hz hzr ↦ ?_⟩⟩
  · exact hCspl (Y R) (Y R) R (κ R) hNR hG hP z hz (max BY 0) (le_max_right _ _)
      (fun d ↦ (hBYR d z hz).trans (le_max_left _ _))
  · rw [splicedRotationField_matrix_left ρ hNR hF hG hP d hz hzl]
    change (1 : M₃) * _ * _ = _
    rw [Matrix.one_mul]
  · rw [splicedRotationField_matrix_right ρ hNR hF hG hP d hz hzr]
    change (1 : M₃) * _ * _ = _
    rw [Matrix.one_mul]

/-- **Neck rotation fields with data fixed before `R`.** -/
theorem exists_neckRotationFields (a b : C(Square, D → UnitSphere)) (c : D → UnitSphere)
    (ha : ∀ d, ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap (stripSphereCoordinate a d)) S₀)
    (hb : ∀ d, ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap (stripSphereCoordinate b d)) S₀)
    {Ba Bb : ℝ}
    (hBa : ∀ d, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun z ↦ rawPt (stripMap (stripSphereCoordinate a d) z)) S₀ z‖ ≤ Ba)
    (hBb : ∀ d, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun z ↦ rawPt (stripMap (stripSphereCoordinate b d) z)) S₀ z‖ ≤ Bb)
    (hea : ∀ t, a (chordFinish, t) = c) (heb : ∀ t, b (chordStart, t) = c)
    (Y : ℝ → C(Square, D → UnitSphere)) (κ : ℝ → ℝ)
    (hN : ∀ᶠ R in atTop, NeckSplice (Y R) a b R (κ R))
    (hclose : ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop, ∀ z ∈ S₀, |z.1 - κ R| ≤ 1 →
      dist (stripMap (Y R) z) c ≤ η)
    {BY : ℝ} (hBY : ∀ᶠ R in atTop, ∀ d, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun z ↦ rawPt (stripMap (Y R) z d)) S₀ z‖ ≤ BY) :
    ∃ (Ta : ∀ d, SphereStripTransport (stripSphereCoordinate a d))
      (Tb : ∀ d, SphereStripTransport (stripSphereCoordinate b d)) (Cf : ℝ),
      ∀ᶠ R in atTop, ∃ RF : RotationField (Y R),
        (∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap RF.matrixMap) S₀ z‖ ≤ Cf) ∧
        (∃ La : D → M₃, (∀ d, La d ∈ SO₃) ∧ ∀ d, ∀ z ∈ S₀, z.1 ≤ κ R - 1 →
          RF.matrix d (stripParameter z.1, chordParameter z.2) =
            stripMap (Ta d).matrix (z.1 + (R / 2 - κ R), z.2) * La d) ∧
        (∃ Lb : D → M₃, (∀ d, Lb d ∈ SO₃) ∧ ∀ d, ∀ z ∈ S₀, κ R + 1 ≤ z.1 →
          RF.matrix d (stripParameter z.1, chordParameter z.2) =
            stripMap (Tb d).matrix (z.1 + (-(R / 2) - κ R), z.2) * Lb d) := by
  obtain ⟨Ta, Tb, Cf, -, -, h⟩ := exists_neckRotationFields_certified a b c ha hb hBa hBb hea heb Y κ
    hN hclose hBY
  exact ⟨Ta, Tb, Cf, h⟩

end Generic

/-! ## The moving preglues -/

section Moving

variable {D : Type} [Fintype D]
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form} {P : StripData form}
  {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

omit [FiniteDimensional ℝ V] in
/-- The straightened ambient derivative of a piece equals the unstraightened one (zero
Hamiltonian). -/
theorem straight_bound_of_zero {γ : C(ChordInterval, Target)}
    (C : ChordFlowCoordinates P L₀ L₁ γ V) (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (m : C(Square, Target)) {B : ℝ}
    (hB : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap m z)) S₀ z‖ ≤ B) :
    ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (C.straight m z)) S₀ z‖ ≤ B := by
  intro z hz
  have hEq : EqOn (fun z ↦ incl (C.straight m z)) (fun z ↦ incl (stripMap m z)) S₀ :=
    fun w hw ↦ by simp only [zeroCoordinates_straight_eq C hH m hw]
  rw [fderivWithin_congr' hEq hz]
  exact hB z hz

omit [FiniteDimensional ℝ V] in
/-- The ambient derivative of the strip map equals that of the straightened map (zero
Hamiltonian). -/
theorem stripMap_bound_of_straight {γ : C(ChordInterval, Target)}
    (C : ChordFlowCoordinates P L₀ L₁ γ V) (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (m : C(Square, Target)) {B : ℝ}
    (hB : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (C.straight m z)) S₀ z‖ ≤ B) :
    ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap m z)) S₀ z‖ ≤ B := by
  intro z hz
  have hEq : EqOn (fun z ↦ incl (stripMap m z)) (fun z ↦ incl (C.straight m z)) S₀ :=
    fun w hw ↦ by simp only [zeroCoordinates_straight_eq C hH m hw]
  rw [fderivWithin_congr' hEq hz]
  exact hB z hz

/-- Sphere closeness from closeness in the edge-first ambient. -/
theorem sphereCoords_close {Y : ℝ → C(Square, Target)} (κ : ℝ → ℝ) (x₀ : Target)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop, ∀ z ∈ S₀, |z.1 - κ R| ≤ 1 →
      dist (stripMap (Y R) z) x₀ ≤ η) :
    ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop, ∀ z ∈ S₀, |z.1 - κ R| ≤ 1 →
      dist (stripMap (sphereCoordsC (Y R)) z) (sphereCoords x₀) ≤ η := by
  intro η hη
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
    (continuous_sphereCoords (D := D)).continuousAt η hη
  filter_upwards [h (δ / 2) (half_pos hδ)] with R hR z hz hz1
  exact (hcont (lt_of_le_of_lt (hR z hz hz1) (half_lt_self hδ))).le

section Negative

variable {input : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V) (hH : ∀ t x, P.hamiltonian (t, x) = 0)
  (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)
  (hcol : NegativeExactCollar K lower upper P L₀ L₁)

include hH hcol in
/-- **The ambient first jet of the negative moving preglue, uniform in `R`.** -/
theorem exists_negative_moving_map_bound
    (hBu : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap u.map z)) S₀ z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) S₀ z‖ ≤ B) :
    ∃ B : ℝ, ∀ᶠ R : ℝ in atTop, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun z ↦ incl (stripMap (negativeBreakingPreglue C w u R) z)) S₀ z‖ ≤ B := by
  obtain ⟨Bu, hBu⟩ := hBu
  obtain ⟨Bw, hBw⟩ := hBw
  obtain ⟨B, hB⟩ := exists_negative_straight_fderiv_bound C w u incl hcol
    (straight_bound_of_zero C hH u.map hBu) (straight_bound_of_zero C hH w.map hBw)
  exact ⟨B, hB.mono fun R hR ↦ stripMap_bound_of_straight C hH _ hR⟩

include hH hcol in
/-- **Spliced rotation fields of the sphere part of the negative moving preglue, with the certificates**
of the fixed transports (`SphereStripCertifiedTails`). -/
theorem exists_negativeMovingRotationFields_certified
    (hBu : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap u.map z)) S₀ z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) S₀ z‖ ≤ B) :
    ∃ (Ta : ∀ i, SphereStripTransport (stripSphereCoordinate (sphereCoordsC u.map) i))
      (Tb : ∀ i, SphereStripTransport (stripSphereCoordinate (sphereCoordsC w.map) i)) (Cf : ℝ),
      (∀ i, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC u.map) i) (Ta i).matrix) ∧
      (∀ i, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC w.map) i) (Tb i).matrix) ∧
      ∀ᶠ R in atTop, ∃ RF : RotationField (sphereCoordsC (negativeBreakingPreglue C w u R)),
        (∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap RF.matrixMap) S₀ z‖ ≤ Cf) ∧
        (∃ La : Bool ⊕ D → M₃, (∀ i, La i ∈ SO₃) ∧ ∀ i, ∀ z ∈ S₀, z.1 ≤ -(R / 2) - 1 →
          RF.matrix i (stripParameter z.1, chordParameter z.2) =
            stripMap (Ta i).matrix (z.1 + (R / 2 - -(R / 2)), z.2) * La i) ∧
        (∃ Lb : Bool ⊕ D → M₃, (∀ i, Lb i ∈ SO₃) ∧ ∀ i, ∀ z ∈ S₀, -(R / 2) + 1 ≤ z.1 →
          RF.matrix i (stripParameter z.1, chordParameter z.2) =
            stripMap (Tb i).matrix (z.1 + (-(R / 2) - -(R / 2)), z.2) * Lb i) := by
  obtain ⟨Bu, hBu'⟩ := hBu
  obtain ⟨Bw, hBw'⟩ := hBw
  obtain ⟨B, hB⟩ := exists_negative_moving_map_bound C hH w u hcol ⟨Bu, hBu'⟩ ⟨Bw, hBw'⟩
  obtain ⟨R₀, hR₀⟩ := exists_negativeBreakingPreglueAt C w u hcol
  have hπ := sphereProjBound_nonneg D
  have hconst (t : ChordInterval) : x.val t = x.val chordStart :=
    JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian P hH x t
  have hclose : ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop, ∀ z ∈ S₀, |z.1 - -(R / 2)| ≤ 1 →
      dist (stripMap (negativeBreakingPreglue C w u R) z) (x.val chordStart) ≤ η := by
    intro η hη
    filter_upwards [eventually_negative_neck_close' C w u hcol hη] with R hR z hz hz1
    have h := hR z hz (by rwa [sub_neg_eq_add] at hz1)
    rwa [zeroCoordinates_straightC_eq C hH] at h
  refine exists_neckRotationFields_certified (sphereCoordsC u.map) (sphereCoordsC w.map)
    (sphereCoords (x.val chordStart)) (sphereCoordsC_coordinate_smooth u.map u.smooth)
    (sphereCoordsC_coordinate_smooth w.map w.smooth)
    (Ba := sphereProjBound D * max Bu 0) (Bb := sphereProjBound D * max Bw 0)
    (fun i z hz ↦ (norm_fderivWithin_raw_sphereCoordsC_le u.map u.smooth i hz).trans
      (mul_le_mul (norm_sphereProj_le i) ((hBu' z hz).trans (le_max_left _ _)) (norm_nonneg _) hπ))
    (fun i z hz ↦ (norm_fderivWithin_raw_sphereCoordsC_le w.map w.smooth i hz).trans
      (mul_le_mul (norm_sphereProj_le i) ((hBw' z hz).trans (le_max_left _ _)) (norm_nonneg _) hπ))
    (fun t ↦ ?_) (fun t ↦ ?_) (fun R ↦ sphereCoordsC (negativeBreakingPreglue C w u R))
    (fun R ↦ -(R / 2)) ?_ (sphereCoords_close _ _ hclose) (BY := sphereProjBound D * max B 0) ?_
  · change sphereCoords (u.map (chordFinish, t)) = sphereCoords (x.val chordStart)
    rw [u.atInput t, hconst t]
  · change sphereCoords (w.map (chordStart, t)) = sphereCoords (x.val chordStart)
    rw [w.atOutput t, hconst t]
  · filter_upwards [eventually_ge_atTop R₀] with R hR
    exact negative_neckSplice C w u (hR₀.at_length R hR)
  · filter_upwards [eventually_ge_atTop R₀, hB] with R hR hBR
    intro i z hz
    rw [fderivWithin_congr' (fun w _ ↦ raw_stripMap_sphereCoordsC _ i w) hz]
    exact (norm_fderivWithin_raw_sphereCoordsC_le _ (hR₀.at_length R hR).smooth i hz).trans
      (mul_le_mul (norm_sphereProj_le i) ((hBR z hz).trans (le_max_left _ _)) (norm_nonneg _) hπ)

include hH hcol in
/-- **Spliced rotation fields of the sphere part of the negative moving preglue.** -/
theorem exists_negativeMovingRotationFields
    (hBu : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap u.map z)) S₀ z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) S₀ z‖ ≤ B) :
    ∃ (Ta : ∀ i, SphereStripTransport (stripSphereCoordinate (sphereCoordsC u.map) i))
      (Tb : ∀ i, SphereStripTransport (stripSphereCoordinate (sphereCoordsC w.map) i)) (Cf : ℝ),
      ∀ᶠ R in atTop, ∃ RF : RotationField (sphereCoordsC (negativeBreakingPreglue C w u R)),
        (∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap RF.matrixMap) S₀ z‖ ≤ Cf) ∧
        (∃ La : Bool ⊕ D → M₃, (∀ i, La i ∈ SO₃) ∧ ∀ i, ∀ z ∈ S₀, z.1 ≤ -(R / 2) - 1 →
          RF.matrix i (stripParameter z.1, chordParameter z.2) =
            stripMap (Ta i).matrix (z.1 + (R / 2 - -(R / 2)), z.2) * La i) ∧
        (∃ Lb : Bool ⊕ D → M₃, (∀ i, Lb i ∈ SO₃) ∧ ∀ i, ∀ z ∈ S₀, -(R / 2) + 1 ≤ z.1 →
          RF.matrix i (stripParameter z.1, chordParameter z.2) =
            stripMap (Tb i).matrix (z.1 + (-(R / 2) - -(R / 2)), z.2) * Lb i) := by
  obtain ⟨Ta, Tb, Cf, -, -, h⟩ := exists_negativeMovingRotationFields_certified C hH w u hcol hBu hBw
  exact ⟨Ta, Tb, Cf, h⟩

end Negative

section Positive

variable {output : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V) (hH : ∀ t x, P.hamiltonian (t, x) = 0)
  (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)
  (hcol : PositiveExactCollar K lower upper P L₀ L₁)

include hH hcol in
/-- **The ambient first jet of the positive moving preglue, uniform in `R`.** -/
theorem exists_positive_moving_map_bound
    (hBu : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap u.map z)) S₀ z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) S₀ z‖ ≤ B) :
    ∃ B : ℝ, ∀ᶠ R : ℝ in atTop, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun z ↦ incl (stripMap (positiveBreakingPreglue C w u R) z)) S₀ z‖ ≤ B := by
  obtain ⟨Bu, hBu⟩ := hBu
  obtain ⟨Bw, hBw⟩ := hBw
  obtain ⟨B, hB⟩ := exists_positive_straight_fderiv_bound C w u incl hcol
    (straight_bound_of_zero C hH u.map hBu) (straight_bound_of_zero C hH w.map hBw)
  exact ⟨B, hB.mono fun R hR ↦ stripMap_bound_of_straight C hH _ hR⟩

include hH hcol in
/-- **Spliced rotation fields of the sphere part of the positive moving preglue, with the certificates**
of the fixed transports (`SphereStripCertifiedTails`). -/
theorem exists_positiveMovingRotationFields_certified
    (hBu : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap u.map z)) S₀ z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) S₀ z‖ ≤ B) :
    ∃ (Ta : ∀ i, SphereStripTransport (stripSphereCoordinate (sphereCoordsC w.map) i))
      (Tb : ∀ i, SphereStripTransport (stripSphereCoordinate (sphereCoordsC u.map) i)) (Cf : ℝ),
      (∀ i, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC w.map) i) (Ta i).matrix) ∧
      (∀ i, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC u.map) i) (Tb i).matrix) ∧
      ∀ᶠ R in atTop, ∃ RF : RotationField (sphereCoordsC (positiveBreakingPreglue C w u R)),
        (∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap RF.matrixMap) S₀ z‖ ≤ Cf) ∧
        (∃ La : Bool ⊕ D → M₃, (∀ i, La i ∈ SO₃) ∧ ∀ i, ∀ z ∈ S₀, z.1 ≤ R / 2 - 1 →
          RF.matrix i (stripParameter z.1, chordParameter z.2) =
            stripMap (Ta i).matrix (z.1 + (R / 2 - R / 2), z.2) * La i) ∧
        (∃ Lb : Bool ⊕ D → M₃, (∀ i, Lb i ∈ SO₃) ∧ ∀ i, ∀ z ∈ S₀, R / 2 + 1 ≤ z.1 →
          RF.matrix i (stripParameter z.1, chordParameter z.2) =
            stripMap (Tb i).matrix (z.1 + (-(R / 2) - R / 2), z.2) * Lb i) := by
  obtain ⟨Bu, hBu'⟩ := hBu
  obtain ⟨Bw, hBw'⟩ := hBw
  obtain ⟨B, hB⟩ := exists_positive_moving_map_bound C hH w u hcol ⟨Bu, hBu'⟩ ⟨Bw, hBw'⟩
  obtain ⟨R₀, hR₀⟩ := exists_positiveBreakingPreglueAt C w u hcol
  have hπ := sphereProjBound_nonneg D
  have hconst (t : ChordInterval) : x.val t = x.val chordStart :=
    JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian P hH x t
  have hclose : ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop, ∀ z ∈ S₀, |z.1 - R / 2| ≤ 1 →
      dist (stripMap (positiveBreakingPreglue C w u R) z) (x.val chordStart) ≤ η := by
    intro η hη
    filter_upwards [eventually_positive_neck_close' C w u hcol hη] with R hR z hz hz1
    have h := hR z hz hz1
    rwa [zeroCoordinates_straightC_eq C hH] at h
  refine exists_neckRotationFields_certified (sphereCoordsC w.map) (sphereCoordsC u.map)
    (sphereCoords (x.val chordStart)) (sphereCoordsC_coordinate_smooth w.map w.smooth)
    (sphereCoordsC_coordinate_smooth u.map u.smooth)
    (Ba := sphereProjBound D * max Bw 0) (Bb := sphereProjBound D * max Bu 0)
    (fun i z hz ↦ (norm_fderivWithin_raw_sphereCoordsC_le w.map w.smooth i hz).trans
      (mul_le_mul (norm_sphereProj_le i) ((hBw' z hz).trans (le_max_left _ _)) (norm_nonneg _) hπ))
    (fun i z hz ↦ (norm_fderivWithin_raw_sphereCoordsC_le u.map u.smooth i hz).trans
      (mul_le_mul (norm_sphereProj_le i) ((hBu' z hz).trans (le_max_left _ _)) (norm_nonneg _) hπ))
    (fun t ↦ ?_) (fun t ↦ ?_) (fun R ↦ sphereCoordsC (positiveBreakingPreglue C w u R))
    (fun R ↦ R / 2) ?_ (sphereCoords_close _ _ hclose) (BY := sphereProjBound D * max B 0) ?_
  · change sphereCoords (w.map (chordFinish, t)) = sphereCoords (x.val chordStart)
    rw [w.atInput t, hconst t]
  · change sphereCoords (u.map (chordStart, t)) = sphereCoords (x.val chordStart)
    rw [u.atOutput t, hconst t]
  · filter_upwards [eventually_ge_atTop R₀] with R hR
    exact positive_neckSplice C w u (hR₀.at_length R hR)
  · filter_upwards [eventually_ge_atTop R₀, hB] with R hR hBR
    intro i z hz
    rw [fderivWithin_congr' (fun w _ ↦ raw_stripMap_sphereCoordsC _ i w) hz]
    exact (norm_fderivWithin_raw_sphereCoordsC_le _ (hR₀.at_length R hR).smooth i hz).trans
      (mul_le_mul (norm_sphereProj_le i) ((hBR z hz).trans (le_max_left _ _)) (norm_nonneg _) hπ)

include hH hcol in
/-- **Spliced rotation fields of the sphere part of the positive moving preglue.** -/
theorem exists_positiveMovingRotationFields
    (hBu : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap u.map z)) S₀ z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) S₀ z‖ ≤ B) :
    ∃ (Ta : ∀ i, SphereStripTransport (stripSphereCoordinate (sphereCoordsC w.map) i))
      (Tb : ∀ i, SphereStripTransport (stripSphereCoordinate (sphereCoordsC u.map) i)) (Cf : ℝ),
      ∀ᶠ R in atTop, ∃ RF : RotationField (sphereCoordsC (positiveBreakingPreglue C w u R)),
        (∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap RF.matrixMap) S₀ z‖ ≤ Cf) ∧
        (∃ La : Bool ⊕ D → M₃, (∀ i, La i ∈ SO₃) ∧ ∀ i, ∀ z ∈ S₀, z.1 ≤ R / 2 - 1 →
          RF.matrix i (stripParameter z.1, chordParameter z.2) =
            stripMap (Ta i).matrix (z.1 + (R / 2 - R / 2), z.2) * La i) ∧
        (∃ Lb : Bool ⊕ D → M₃, (∀ i, Lb i ∈ SO₃) ∧ ∀ i, ∀ z ∈ S₀, R / 2 + 1 ≤ z.1 →
          RF.matrix i (stripParameter z.1, chordParameter z.2) =
            stripMap (Tb i).matrix (z.1 + (-(R / 2) - R / 2), z.2) * Lb i) := by
  obtain ⟨Ta, Tb, Cf, -, -, h⟩ := exists_positiveMovingRotationFields_certified C hH w u hcol hBu hBw
  exact ⟨Ta, Tb, Cf, h⟩

end Positive

end Moving

end JainFirst.Unconditional.ContinuationBreakingFrames
