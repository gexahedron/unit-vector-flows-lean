module

public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingSplice
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesSplice

/-!
# Exact splice formula certificates for moving continuation frames

The zero-Hamiltonian end straightening is literally the identity. The moving
sphere-frame construction can therefore retain its identity-flow spliced
matrix and both original alignments. Certified transports are selected once
before the neck; each frame, its two alignments and its formula are selected
together, preserving the original O3 identities and first-jet bounds.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 180000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "S₀" => Floer.closedStrip

section Generic

variable {D : Type} [Fintype D]

/-- The whole actual matrix formula and both alignments, with the original
fixed certified transport fields and the actual physical neck splice. -/
structure NeckRotationFormula {a b : C(Square, D → UnitSphere)}
    (Ta : ∀ d, SphereStripTransport (stripSphereCoordinate a d))
    (Tb : ∀ d, SphereStripTransport (stripSphereCoordinate b d))
    (c : D → UnitSphere) (Y : C(Square, D → UnitSphere)) (R κ : ℝ)
    (RF : RotationField Y) (La Lb : D → M₃) : Prop where
  fixed : ∀ d, SpliceFixed (Ta d) (Tb d) (c d) (unitOrtho (c d))
  neck : NeckSplice Y a b R κ
  good : ∀ d, (neckSpliceData neck d).Good (Ta d) (Tb d) (c d) (unitOrtho (c d))
  matrix_eq : ∀ d, RF.matrix d = splicedMatrix (idRotationFamily D) neck fixed good d
  left_eq : ∀ d, La d = ContinuationBreakingFrames.leftAlign (idRotationFamily D) neck fixed good d
  right_eq : ∀ d, Lb d = ContinuationBreakingFrames.rightAlign (idRotationFamily D) neck fixed good d

/-- The existing certified neck construction, retaining the exact matrix
formula as well as the original bounds and both off-window identities. -/
theorem exists_neckRotationFields_formula (a b : C(Square, D → UnitSphere)) (c : D → UnitSphere)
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
      ∀ᶠ R in atTop, ∃ (RF : RotationField (Y R)) (La Lb : D → M₃),
        (∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap RF.matrixMap) S₀ z‖ ≤ Cf) ∧
        (∀ d, La d ∈ SO₃) ∧
        (∀ d, ∀ z ∈ S₀, z.1 ≤ κ R - 1 →
          RF.matrix d (stripParameter z.1, chordParameter z.2) =
            stripMap (Ta d).matrix (z.1 + (R / 2 - κ R), z.2) * La d) ∧
        (∀ d, Lb d ∈ SO₃) ∧
        (∀ d, ∀ z ∈ S₀, κ R + 1 ≤ z.1 →
          RF.matrix d (stripParameter z.1, chordParameter z.2) =
            stripMap (Tb d).matrix (z.1 + (-(R / 2) - κ R), z.2) * Lb d) ∧
        NeckRotationFormula Ta Tb c (Y R) R (κ R) RF La Lb := by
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
  refine ⟨splicedRotationField ρ hNR hF hG hP,
    ContinuationBreakingFrames.leftAlign ρ hNR hF hG,
    ContinuationBreakingFrames.rightAlign ρ hNR hF hG,
    fun z hz ↦ ?_, leftAlign_mem ρ hNR hF hG, fun d z hz hzl ↦ ?_,
    rightAlign_mem ρ hNR hF hG, fun d z hz hzr ↦ ?_,
    ⟨hF, hNR, hG, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · exact hCspl (Y R) (Y R) R (κ R) hNR hG hP z hz (max BY 0) (le_max_right _ _)
      (fun d ↦ (hBYR d z hz).trans (le_max_left _ _))
  · rw [splicedRotationField_matrix_left ρ hNR hF hG hP d hz hzl]
    change (1 : M₃) * _ * _ = _
    rw [Matrix.one_mul]
  · rw [splicedRotationField_matrix_right ρ hNR hF hG hP d hz hzr]
    change (1 : M₃) * _ * _ = _
    rw [Matrix.one_mul]

end Generic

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

section Negative

variable {input : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V) (hH : ∀ t x, P.hamiltonian (t, x) = 0)
  (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)
  (hcol : NegativeExactCollar K lower upper P L₀ L₁)

include hH hcol in
/-- The actual negative moving splice retains its identity-flow formula. -/
theorem exists_negativeMovingRotationFormula
    (hBu : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap u.map z)) S₀ z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) S₀ z‖ ≤ B) :
    ∃ (Ta : ∀ i, SphereStripTransport (stripSphereCoordinate (sphereCoordsC u.map) i))
      (Tb : ∀ i, SphereStripTransport (stripSphereCoordinate (sphereCoordsC w.map) i)) (Cf : ℝ),
      (∀ i, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC u.map) i) (Ta i).matrix) ∧
      (∀ i, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC w.map) i) (Tb i).matrix) ∧
      ∀ᶠ R in atTop,
        ∃ (RF : RotationField (sphereCoordsC (negativeBreakingPreglue C w u R)))
          (La Lb : Bool ⊕ D → M₃),
          (∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap RF.matrixMap) S₀ z‖ ≤ Cf) ∧
          (∀ i, La i ∈ SO₃) ∧
          (∀ i, ∀ z ∈ S₀, z.1 ≤ -(R / 2) - 1 →
            RF.matrix i (stripParameter z.1, chordParameter z.2) =
              stripMap (Ta i).matrix (z.1 + (R / 2 - -(R / 2)), z.2) * La i) ∧
          (∀ i, Lb i ∈ SO₃) ∧
          (∀ i, ∀ z ∈ S₀, -(R / 2) + 1 ≤ z.1 →
            RF.matrix i (stripParameter z.1, chordParameter z.2) =
              stripMap (Tb i).matrix (z.1 + (-(R / 2) - -(R / 2)), z.2) * Lb i) ∧
          NeckRotationFormula Ta Tb (sphereCoords (x.val chordStart))
            (sphereCoordsC (negativeBreakingPreglue C w u R)) R (-(R / 2)) RF La Lb := by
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
  refine exists_neckRotationFields_formula (sphereCoordsC u.map) (sphereCoordsC w.map)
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

end Negative

section Positive

variable {output : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V) (hH : ∀ t x, P.hamiltonian (t, x) = 0)
  (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)
  (hcol : PositiveExactCollar K lower upper P L₀ L₁)

include hH hcol in
/-- The actual positive moving splice retains its identity-flow formula. -/
theorem exists_positiveMovingRotationFormula
    (hBu : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap u.map z)) S₀ z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) S₀ z‖ ≤ B) :
    ∃ (Ta : ∀ i, SphereStripTransport (stripSphereCoordinate (sphereCoordsC w.map) i))
      (Tb : ∀ i, SphereStripTransport (stripSphereCoordinate (sphereCoordsC u.map) i)) (Cf : ℝ),
      (∀ i, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC w.map) i) (Ta i).matrix) ∧
      (∀ i, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC u.map) i) (Tb i).matrix) ∧
      ∀ᶠ R in atTop,
        ∃ (RF : RotationField (sphereCoordsC (positiveBreakingPreglue C w u R)))
          (La Lb : Bool ⊕ D → M₃),
          (∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap RF.matrixMap) S₀ z‖ ≤ Cf) ∧
          (∀ i, La i ∈ SO₃) ∧
          (∀ i, ∀ z ∈ S₀, z.1 ≤ (R / 2) - 1 →
            RF.matrix i (stripParameter z.1, chordParameter z.2) =
              stripMap (Ta i).matrix (z.1 + (R / 2 - (R / 2)), z.2) * La i) ∧
          (∀ i, Lb i ∈ SO₃) ∧
          (∀ i, ∀ z ∈ S₀, (R / 2) + 1 ≤ z.1 →
            RF.matrix i (stripParameter z.1, chordParameter z.2) =
              stripMap (Tb i).matrix (z.1 + (-(R / 2) - (R / 2)), z.2) * Lb i) ∧
          NeckRotationFormula Ta Tb (sphereCoords (x.val chordStart))
            (sphereCoordsC (positiveBreakingPreglue C w u R)) R (R / 2) RF La Lb := by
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
  refine exists_neckRotationFields_formula (sphereCoordsC w.map) (sphereCoordsC u.map)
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

end Positive

end Moving

end JainFirst.Unconditional.ContinuationEquationContinuity
