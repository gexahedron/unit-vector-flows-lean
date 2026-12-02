module

public import JainFirst.Unconditional.Extraction.EnergyArea.SelectedTerms
public import JainFirst.NativeInterface.V2.ConsecutiveBlockSeparation
import all JainFirst.Unconditional.Extraction.EnergyArea.SelectedTerms
import Mathlib.Algebra.Order.Chebyshev

/-!
# The Poisson part of the curvature of the selected data

Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, §8g: the curvature contains the Poisson
bracket `{K(∂_s), K(∂_t)}`. For the selected block data at a point `z`:

* at most one block mask is nonzero (`blockMask_eq_zero_of_ne_active`), and the neck part is a
  single strip datum `a · H_{B₀}(τ, ·)`, whose bracket with itself vanishes;
* every bracket involving a seed term of `(r, B)` carries the seed weight, hence lives on the core
  disc of `B`, where the height `Im w ≥ (3/4) width_B` bounds `|dτ| ≤ ‖dw‖ / width_B`.

So the Poisson part is at most `κ ‖dw‖² Σ_B 1[core disc of B] / width_B²`
(`selectedForm_poisson_le`), with `κ` depending only on the arity and the Poisson bounds of the
strip Hamiltonians and seed fields (`SeedBounds`).
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false
-- (transparency respected in this module)

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.NativeInterface.V2.MarkedAffineSplice

local notation "Λ" => V5.Native.HamiltonianSeedParameters

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Fₛ" => sphereProductForm (Dart E)

variable {n : ℕ}

theorem poissonBracket_mul_right {f g : Mₛ → ℝ} (c : ℝ) (x : Mₛ) :
    (sphereProductForm (Dart E)).poissonBracket f (fun y ↦ c * g y) x = c * (sphereProductForm (Dart E)).poissonBracket f g x := by
  have he : (fun y ↦ c * g y) = c • g := rfl
  rw [he, SmoothTwoForm.poissonBracket_const_smul_right, smul_eq_mul]

theorem poissonBracket_mul_left {f g : Mₛ → ℝ} (c : ℝ) (x : Mₛ) :
    (sphereProductForm (Dart E)).poissonBracket (fun y ↦ c * f y) g x = c * (sphereProductForm (Dart E)).poissonBracket f g x := by
  have he : (fun y ↦ c * f y) = c • f := rfl
  rw [he, SmoothTwoForm.poissonBracket_const_smul_left, smul_eq_mul]

/-- The core coordinate of a block has derivative at most `‖dw‖ / width`. -/
theorem norm_fderiv_blockCoreDomainCoordinate_le (d : PolygonDomain n) {z : ℂ}
    (hz : z ∈ openDisc) (B : ConsecutiveMarkBlock n) :
    ‖fderiv ℝ (blockCoreDomainCoordinate d B) z‖ ≤
      ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ / B.width (finiteCoordinate d) := by
  obtain ⟨A', hA', hb⟩ := coreCoordinate_hasFDerivAt (outputHalfPlaneCoordinate_hasFDerivAt' d hz)
    (finiteCoordinate d B.first) (B.width (finiteCoordinate d))
    (B.width_nonneg (coordinate_strictMono d).monotone)
  rw [blockCoreDomainCoordinate_eq', hA'.fderiv]
  exact hb

/-- The transverse time of a block has derivative at most `‖dw‖ / (π r)`. -/
theorem norm_fderiv_affineNeckTime_le (d : PolygonDomain n) {z : ℂ} (hz : z ∈ openDisc)
    (i : Fin n) :
    ‖fderiv ℝ (affineNeckTime d i) z‖ ≤ ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ /
      (Real.pi * ‖outputHalfPlaneCoordinate d z - finiteCoordinate d i‖) := by
  have hzs := openDisc_mem_surface d hz
  obtain ⟨t', ht, htb⟩ := neckTimeW_hasFDerivAt (c := (finiteCoordinate d i : ℂ)) (ofReal_im _)
    (outputHalfPlaneCoordinate_im_nonneg d hzs) (outputHalfPlaneCoordinate_ne_mark d hzs i)
  have hc := ht.comp z (outputHalfPlaneCoordinate_hasFDerivAt' d hz)
  rw [affineNeckTime_eq_neckTimeW,
    show (fun z ↦ neckTimeW (finiteCoordinate d i : ℂ) (outputHalfPlaneCoordinate d z)) =
      neckTimeW (finiteCoordinate d i : ℂ) ∘ outputHalfPlaneCoordinate d from rfl, hc.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc ‖t'‖ * ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ ≤
      1 / (Real.pi * ‖outputHalfPlaneCoordinate d z - finiteCoordinate d i‖) *
        ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ := by gcongr
    _ = _ := by ring

/-- The neck part of the selected form at a point is a single strip datum. -/
theorem exists_neck_single (hn : 1 ≤ n) (X : Fin (n + 1) → Option V2.Label)
    (d : PolygonDomain n) {z : ℂ} (hz : z ∈ openDisc) :
    ∃ B₀ : ConsecutiveMarkBlock n, ∀ (v : ℂ) (x : Mₛ),
      (∑ B : ConsecutiveMarkBlock n, neckTerm G φ X d B z x) v =
        (blockMask (finiteCoordinate d) B₀ (outputHalfPlaneCoordinate d z) *
          fderiv ℝ (affineNeckTime d B₀.first) z v) *
        (blockPairData (Polygon.selectedPair G φ) X B₀).hamiltonian
          (affineNeckTime d B₀.first z, x) := by
  classical
  have hzs := openDisc_mem_surface d hz
  have hy := coordinate_strictMono d
  have hw : ∀ i, outputHalfPlaneCoordinate d z ≠ (finiteCoordinate d i : ℂ) :=
    fun i ↦ outputHalfPlaneCoordinate_ne_mark d hzs i
  have hterm (B : ConsecutiveMarkBlock n) (v : ℂ) (x : Mₛ) : neckTerm G φ X d B z x v =
      (blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) *
        fderiv ℝ (affineNeckTime d B.first) z v) *
      (blockPairData (Polygon.selectedPair G φ) X B).hamiltonian (affineNeckTime d B.first z, x) := by
    unfold neckTerm
    simp only [smul_apply, smul_eq_mul]
    ring
  by_cases hact : ∃ B, blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) ≠ 0
  · obtain ⟨B₀, hB₀⟩ := hact
    refine ⟨B₀, fun v x ↦ ?_⟩
    rw [sum_apply, Finset.sum_eq_single B₀]
    · exact hterm B₀ v x
    · intro C _ hC
      rw [hterm, blockMask_eq_zero_of_ne_active hy hw (Ne.symm hC) hB₀]
      ring
    · simp
  · push Not at hact
    refine ⟨ConsecutiveMarkBlock.entire hn, fun v x ↦ ?_⟩
    rw [sum_apply, hact]
    simp only [zero_mul]
    exact Finset.sum_eq_zero fun C _ ↦ by rw [hterm, hact]; ring

/-- The seed part of the selected form, evaluated, as a sum over the pairs `(r, B)`. -/
theorem seed_sum_apply (a : Λ) (d : PolygonDomain n) (z : ℂ) (v : ℂ) (x : Mₛ) :
    (∑ r ∈ Finset.Icc 2 n, ∑ B : ConsecutiveMarkBlock n, seedTerm a d r B z x) v =
      ∑ j ∈ Finset.Icc 2 n ×ˢ (Finset.univ : Finset (ConsecutiveMarkBlock n)),
        seedWeight d j.1 j.2 z * Polygon.selectedSeed E j.1 a (blockCoreDomainCoordinate d j.2 z) x
          (fderiv ℝ (blockCoreDomainCoordinate d j.2) z v) := by
  rw [Finset.sum_product, sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sum_apply]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  unfold seedTerm
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]

/-- The weight of a core disc: `1[core disc of B] / width_B`. -/
@[expose] def coreWeight (d : PolygonDomain n) (B : ConsecutiveMarkBlock n) (z : ℂ) : ℝ :=
  coreIndicator (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) / B.width (finiteCoordinate d)

theorem coreWeight_nonneg (d : PolygonDomain n) (B : ConsecutiveMarkBlock n) (z : ℂ) :
    0 ≤ coreWeight d B z :=
  div_nonneg (coreIndicator_nonneg _ _ _) (B.width_nonneg (coordinate_strictMono d).monotone)

theorem coreWeight_sq (d : PolygonDomain n) (B : ConsecutiveMarkBlock n) (z : ℂ) :
    coreWeight d B z ^ 2 =
      coreIndicator (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) /
        B.width (finiteCoordinate d) ^ 2 := by
  unfold coreWeight
  rw [div_pow]
  congr 1
  unfold coreIndicator
  by_cases h : blockCoreCoordinate (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) ∈
      closedBall Complex.I (1 / 4)
  · rw [indicator_of_mem h, Pi.one_apply, one_pow]
  · rw [indicator_of_notMem h]; norm_num

/-- **Neck–seed brackets.** The bracket of the neck Hamiltonian with a seed term `(r, B)` is at
most `2ⁿ P1 ‖dw‖ · coreWeight B`. -/
theorem neck_seed_bracket_le (a : Λ) (d : PolygonDomain n) {z : ℂ} (hz : z ∈ openDisc) (p : Mₛ)
    {Hf : ℝ × Mₛ → ℝ} {t : ℝ} (r : ℕ) (B : ConsecutiveMarkBlock n)
    {v : ℂ} (hv : ‖v‖ = 1) {P1 : ℝ} (hP1 : 0 ≤ P1)
    (hb : ∀ ζ ∈ coreDisc, ∀ (u : ℂ) (x : Mₛ),
      |(sphereProductForm (Dart E)).poissonBracket (fun y ↦ Hf (t, y))
        (fun y ↦ Polygon.selectedSeed E r a ζ y u) x| ≤ P1 * ‖u‖) :
    |(sphereProductForm (Dart E)).poissonBracket (fun y ↦ Hf (t, y))
        (fun y ↦ seedWeight d r B z * Polygon.selectedSeed E r a (blockCoreDomainCoordinate d B z) y
          (fderiv ℝ (blockCoreDomainCoordinate d B) z v)) p| ≤
      2 ^ n * P1 * ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ * coreWeight d B z := by
  rw [poissonBracket_mul_right, abs_mul]
  obtain ⟨-, -, -, hφz⟩ := seedWeight_hasFDerivAt_disc d hz r B
  have hW := B.width_nonneg (coordinate_strictMono d).monotone
  have hA := norm_nonneg (fderiv ℝ (outputHalfPlaneCoordinate d) z)
  have hu : ‖fderiv ℝ (blockCoreDomainCoordinate d B) z v‖ ≤
      ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ / B.width (finiteCoordinate d) :=
    ((fderiv ℝ (blockCoreDomainCoordinate d B) z).le_opNorm v).trans
      (by rw [hv, mul_one]; exact norm_fderiv_blockCoreDomainCoordinate_le d hz B)
  unfold coreWeight
  by_cases hin : blockCoreCoordinate (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) ∈
      closedBall Complex.I (1 / 4)
  · have hci : coreIndicator (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = 1 := by
      unfold coreIndicator; rw [indicator_of_mem hin, Pi.one_apply]
    rw [hci] at hφz ⊢
    have hin' : blockCoreDomainCoordinate d B z ∈ coreDisc := by
      rw [blockCoreDomainCoordinate_apply]; exact hin
    have h1 := hb _ hin' (fderiv ℝ (blockCoreDomainCoordinate d B) z v) p
    calc |seedWeight d r B z| * |(sphereProductForm (Dart E)).poissonBracket (fun y ↦ Hf (t, y))
          (fun y ↦ Polygon.selectedSeed E r a (blockCoreDomainCoordinate d B z) y
            (fderiv ℝ (blockCoreDomainCoordinate d B) z v)) p|
        ≤ (2 ^ n * 1) * (P1 * (‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ /
            B.width (finiteCoordinate d))) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = _ := by ring
  · have hci : coreIndicator (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = 0 := by
      unfold coreIndicator; rw [indicator_of_notMem hin]
    rw [hci, mul_zero] at hφz
    rw [hci, le_antisymm hφz (abs_nonneg _)]
    simp

/-- **Seed–seed brackets.** -/
theorem seed_seed_bracket_le (a : Λ) (d : PolygonDomain n) {z : ℂ} (hz : z ∈ openDisc) (p : Mₛ)
    (r r' : ℕ) (B B' : ConsecutiveMarkBlock n) {v v' : ℂ} (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1)
    {P2 : ℝ} (hP2 : 0 ≤ P2)
    (hb : ∀ ζ ∈ coreDisc, ∀ ζ' ∈ coreDisc, ∀ (u u' : ℂ) (x : Mₛ),
      |(sphereProductForm (Dart E)).poissonBracket (fun y ↦ Polygon.selectedSeed E r a ζ y u)
        (fun y ↦ Polygon.selectedSeed E r' a ζ' y u') x| ≤ P2 * ‖u‖ * ‖u'‖) :
    |(sphereProductForm (Dart E)).poissonBracket
        (fun y ↦ seedWeight d r B z * Polygon.selectedSeed E r a (blockCoreDomainCoordinate d B z) y
          (fderiv ℝ (blockCoreDomainCoordinate d B) z v))
        (fun y ↦ seedWeight d r' B' z *
          Polygon.selectedSeed E r' a (blockCoreDomainCoordinate d B' z) y
            (fderiv ℝ (blockCoreDomainCoordinate d B') z v')) p| ≤
      4 ^ n * P2 * ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ ^ 2 *
        (coreWeight d B z * coreWeight d B' z) := by
  rw [poissonBracket_mul_left, poissonBracket_mul_right, abs_mul, abs_mul]
  obtain ⟨-, -, -, hφ⟩ := seedWeight_hasFDerivAt_disc d hz r B
  obtain ⟨-, -, -, hφ'⟩ := seedWeight_hasFDerivAt_disc d hz r' B'
  have hA := norm_nonneg (fderiv ℝ (outputHalfPlaneCoordinate d) z)
  have hu (C : ConsecutiveMarkBlock n) {u : ℂ} (hu : ‖u‖ = 1) :
      ‖fderiv ℝ (blockCoreDomainCoordinate d C) z u‖ ≤
        ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ / C.width (finiteCoordinate d) :=
    ((fderiv ℝ (blockCoreDomainCoordinate d C) z).le_opNorm u).trans
      (by rw [hu, mul_one]; exact norm_fderiv_blockCoreDomainCoordinate_le d hz C)
  unfold coreWeight
  by_cases hin : blockCoreCoordinate (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) ∈
      closedBall Complex.I (1 / 4)
  · by_cases hin2 : blockCoreCoordinate (finiteCoordinate d) B' (outputHalfPlaneCoordinate d z) ∈
        closedBall Complex.I (1 / 4)
    · have hci : coreIndicator (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = 1 := by
        unfold coreIndicator; rw [indicator_of_mem hin, Pi.one_apply]
      have hci2 : coreIndicator (finiteCoordinate d) B' (outputHalfPlaneCoordinate d z) = 1 := by
        unfold coreIndicator; rw [indicator_of_mem hin2, Pi.one_apply]
      rw [hci] at hφ
      rw [hci2] at hφ'
      rw [hci, hci2]
      have hin' : blockCoreDomainCoordinate d B z ∈ coreDisc := by
        rw [blockCoreDomainCoordinate_apply]; exact hin
      have hin2' : blockCoreDomainCoordinate d B' z ∈ coreDisc := by
        rw [blockCoreDomainCoordinate_apply]; exact hin2
      have h1 := hb _ hin' _ hin2'
        (fderiv ℝ (blockCoreDomainCoordinate d B) z v)
        (fderiv ℝ (blockCoreDomainCoordinate d B') z v') p
      have hW := B.width_nonneg (coordinate_strictMono d).monotone
      have hW' := B'.width_nonneg (coordinate_strictMono d).monotone
      calc |seedWeight d r B z| * (|seedWeight d r' B' z| *
            |(sphereProductForm (Dart E)).poissonBracket
              (fun y ↦ Polygon.selectedSeed E r a (blockCoreDomainCoordinate d B z) y
                (fderiv ℝ (blockCoreDomainCoordinate d B) z v))
              (fun y ↦ Polygon.selectedSeed E r' a (blockCoreDomainCoordinate d B' z) y
                (fderiv ℝ (blockCoreDomainCoordinate d B') z v')) p|)
          ≤ (2 ^ n * 1) * ((2 ^ n * 1) * (P2 * (‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ /
              B.width (finiteCoordinate d)) * (‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ /
              B'.width (finiteCoordinate d)))) := by
            gcongr
            exact h1.trans (by gcongr <;> [exact hu B hv; exact hu B' hv'])
        _ = _ := by rw [show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]; ring
    · have hci2 : coreIndicator (finiteCoordinate d) B' (outputHalfPlaneCoordinate d z) = 0 := by
        unfold coreIndicator; rw [indicator_of_notMem hin2]
      rw [hci2, mul_zero] at hφ'
      rw [hci2, le_antisymm hφ' (abs_nonneg _)]
      simp
  · have hci : coreIndicator (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = 0 := by
      unfold coreIndicator; rw [indicator_of_notMem hin]
    rw [hci, mul_zero] at hφ
    rw [hci, le_antisymm hφ (abs_nonneg _)]
    simp

/-- **Neck coefficients on the core discs.** At height `Im w ≥ (3/4) width_B`, the neck
coefficient `β_{B₀} dτ_{B₀}(v)` is at most `‖dw‖ / width_B`. -/
theorem neck_coeff_mul_coreWeight_le (d : PolygonDomain n) {z : ℂ} (hz : z ∈ openDisc)
    (B₀ B : ConsecutiveMarkBlock n) {v : ℂ} (hv : ‖v‖ = 1) :
    |blockMask (finiteCoordinate d) B₀ (outputHalfPlaneCoordinate d z) *
        fderiv ℝ (affineNeckTime d B₀.first) z v| * coreWeight d B z ≤
      ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ * coreWeight d B z ^ 2 := by
  have hA := norm_nonneg (fderiv ℝ (outputHalfPlaneCoordinate d) z)
  have hy := coordinate_strictMono d
  unfold coreWeight
  by_cases hin : blockCoreCoordinate (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) ∈
      closedBall Complex.I (1 / 4)
  · have hci : coreIndicator (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = 1 := by
      unfold coreIndicator; rw [indicator_of_mem hin, Pi.one_apply]
    rw [hci]
    obtain ⟨hWpos, hIm⟩ := height_of_coreIndicator hy.monotone hin
    have hR : 3 / 4 * B.width (finiteCoordinate d) ≤
        ‖outputHalfPlaneCoordinate d z - finiteCoordinate d B₀.first‖ :=
      hIm.trans (im_le_norm_sub_real _ _)
    have hβ := blockMask_le_one (finiteCoordinate d) B₀ (outputHalfPlaneCoordinate d z)
    have hβ0 := blockMask_nonneg (finiteCoordinate d) B₀ (outputHalfPlaneCoordinate d z)
    have hτ : |fderiv ℝ (affineNeckTime d B₀.first) z v| ≤
        ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ / B.width (finiteCoordinate d) := by
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ (affineNeckTime d B₀.first) z).le_opNorm v).trans ?_
      rw [hv, mul_one]
      refine (norm_fderiv_affineNeckTime_le d hz B₀.first).trans ?_
      have hRpos : 0 < ‖outputHalfPlaneCoordinate d z - finiteCoordinate d B₀.first‖ :=
        lt_of_lt_of_le (by positivity) hR
      rw [div_le_div_iff₀ (by positivity) hWpos]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith [mul_le_mul_of_nonneg_left hR hA,
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hpi.le) hA) hRpos.le,
        mul_nonneg hA hWpos.le]
    rw [abs_mul, abs_of_nonneg hβ0]
    calc blockMask (finiteCoordinate d) B₀ (outputHalfPlaneCoordinate d z) *
          |fderiv ℝ (affineNeckTime d B₀.first) z v| * (1 / B.width (finiteCoordinate d))
        ≤ 1 * (‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ / B.width (finiteCoordinate d)) *
            (1 / B.width (finiteCoordinate d)) := by gcongr
      _ = _ := by ring
  · have hci : coreIndicator (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = 0 := by
      unfold coreIndicator; rw [indicator_of_notMem hin]
    rw [hci]
    simp

omit [Fintype E] in
theorem sum_bound_aux {ι : Type*} (S : Finset ι) {c A K : ℝ} {w F : ι → ℝ} (hc : 0 ≤ c)
    (hK : 0 ≤ K * A) (hF : ∀ j ∈ S, F j ≤ K * A * w j) (hcw : ∀ j, c * w j ≤ A * w j ^ 2) :
    c * ∑ j ∈ S, F j ≤ K * A ^ 2 * ∑ j ∈ S, w j ^ 2 := by
  calc c * ∑ j ∈ S, F j ≤ c * ∑ j ∈ S, K * A * w j :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hF) hc
    _ = K * A * ∑ j ∈ S, c * w j := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ K * A * ∑ j ∈ S, A * w j ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hcw j) hK
    _ = K * A ^ 2 * ∑ j ∈ S, w j ^ 2 := by
        rw [← Finset.mul_sum]; ring

omit [Fintype E] in
theorem double_sum_bound_aux {ι : Type*} (S : Finset ι) {K : ℝ} {w : ι → ℝ} {G : ι → ι → ℝ}
    (hK : 0 ≤ K) (hG : ∀ j ∈ S, ∀ k ∈ S, G j k ≤ K * (w j * w k)) :
    ∑ j ∈ S, ∑ k ∈ S, G j k ≤ K * (S.card * ∑ j ∈ S, w j ^ 2) := by
  calc ∑ j ∈ S, ∑ k ∈ S, G j k ≤ ∑ j ∈ S, ∑ k ∈ S, K * (w j * w k) :=
        Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ hG j hj k hk
    _ = K * (∑ j ∈ S, w j) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
    _ ≤ K * (S.card * ∑ j ∈ S, w j ^ 2) := by
        gcongr
        exact sq_sum_le_card_mul_sum_sq

theorem card_product_le (n : ℕ) :
    ((Finset.Icc 2 n ×ˢ (Finset.univ : Finset (ConsecutiveMarkBlock n))).card : ℝ) ≤
      n * Fintype.card (ConsecutiveMarkBlock n) := by
  have h1 : (Finset.Icc 2 n).card ≤ n := (Nat.card_Icc 2 n).le.trans (by omega)
  have h2 : (Finset.Icc 2 n ×ˢ (Finset.univ : Finset (ConsecutiveMarkBlock n))).card ≤
      n * Fintype.card (ConsecutiveMarkBlock n) := by
    simpa only [Finset.card_product, Finset.card_univ] using Nat.mul_le_mul_right _ h1
  exact_mod_cast h2

theorem sum_product_snd_le (n : ℕ) (f : ConsecutiveMarkBlock n → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ j ∈ Finset.Icc 2 n ×ˢ (Finset.univ : Finset (ConsecutiveMarkBlock n)), f j.2 ≤
      n * ∑ b, f b := by
  rw [Finset.sum_product]
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul]
  have h1 : ((Finset.Icc 2 n).card : ℝ) ≤ n := by
    exact_mod_cast (Nat.card_Icc 2 n).le.trans (by omega)
  exact mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun b _ ↦ hf b)

theorem final_poisson_aux {x y w c1 c2 P1 P2 A Q Sc m N s : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hQ0 : 0 ≤ Q)
    (hx : x ≤ c1 * P1 * A ^ 2 * Q) (hy : y ≤ c1 * P1 * A ^ 2 * Q)
    (hw : w ≤ c2 * P2 * A ^ 2 * (Sc * Q)) (hQ : Q ≤ m * s) (hSc0 : 0 ≤ Sc) (hSc : Sc ≤ m * N) :
    x + y + w ≤ (2 * c1 * P1 + c2 * P2 * (m * N)) * m * A ^ 2 * s := by
  have hA : 0 ≤ A ^ 2 := sq_nonneg A
  have e1 : c1 * P1 * A ^ 2 * Q ≤ c1 * P1 * A ^ 2 * (m * s) :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have hms : 0 ≤ m * s := hQ0.trans hQ
  have e2 : c2 * P2 * A ^ 2 * (Sc * Q) ≤ c2 * P2 * A ^ 2 * ((m * N) * (m * s)) := by
    have hSQ : Sc * Q ≤ (m * N) * (m * s) := mul_le_mul hSc hQ hQ0 (hSc0.trans hSc)
    exact mul_le_mul_of_nonneg_left hSQ (by positivity)
  nlinarith [e1, e2]

set_option maxHeartbeats 800000 in
/-- **The Poisson part of the curvature of the selected data.** At a point of the open disc,
`|{K(∂_s), K(∂_t)}| ≤ κ ‖dw‖² Σ_B 1[core disc of B] / width_B²`, with
`κ = (2·2ⁿ P1 + 4ⁿ P2 n N) n` depending only on the arity and the Poisson bounds. -/
theorem selectedForm_poisson_le (a : Λ) (hn : 1 ≤ n) (X : Fin (n + 1) → Option V2.Label)
    (d : PolygonDomain n) {z : ℂ} (hz : z ∈ openDisc) (p : Mₛ) {P1 P2 : ℝ} (hP1 : 0 ≤ P1)
    (hP2 : 0 ≤ P2)
    (hb1 : ∀ B : ConsecutiveMarkBlock n, ∀ r ∈ Finset.Icc 2 n, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ ζ ∈ coreDisc, ∀ (u : ℂ) (x : Mₛ),
      |(sphereProductForm (Dart E)).poissonBracket
        (fun y ↦ (blockPairData (Polygon.selectedPair G φ) X B).hamiltonian (t, y))
        (fun y ↦ Polygon.selectedSeed E r a ζ y u) x| ≤ P1 * ‖u‖)
    (hb2 : ∀ r ∈ Finset.Icc 2 n, ∀ r' ∈ Finset.Icc 2 n, ∀ ζ ∈ coreDisc, ∀ ζ' ∈ coreDisc,
      ∀ (u u' : ℂ) (x : Mₛ),
      |(sphereProductForm (Dart E)).poissonBracket (fun y ↦ Polygon.selectedSeed E r a ζ y u)
        (fun y ↦ Polygon.selectedSeed E r' a ζ' y u') x| ≤ P2 * ‖u‖ * ‖u'‖) :
    |(sphereProductForm (Dart E)).poissonBracket (fun x ↦ selectedTermForm G φ a X d z x 1)
        (fun x ↦ selectedTermForm G φ a X d z x Complex.I) p| ≤
      (2 * 2 ^ n * P1 + 4 ^ n * P2 * (n * Fintype.card (ConsecutiveMarkBlock n))) * n *
        ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ ^ 2 *
        ∑ B : ConsecutiveMarkBlock n,
          coreIndicator (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) /
            B.width (finiteCoordinate d) ^ 2 := by
  classical
  obtain ⟨B₀, hB₀⟩ := exists_neck_single G φ hn X d hz
  have hzs := openDisc_mem_surface d hz
  set S := Finset.Icc 2 n ×ˢ (Finset.univ : Finset (ConsecutiveMarkBlock n)) with hSdef
  set A := ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ with hAdef
  set H₀ := (blockPairData (Polygon.selectedPair G φ) X B₀).hamiltonian with hH₀
  have hf (v : ℂ) : (fun x ↦ selectedTermForm G φ a X d z x v) = fun x ↦
      (blockMask (finiteCoordinate d) B₀ (outputHalfPlaneCoordinate d z) *
          fderiv ℝ (affineNeckTime d B₀.first) z v) * H₀ (affineNeckTime d B₀.first z, x) +
        ∑ j ∈ S, seedWeight d j.1 j.2 z *
          Polygon.selectedSeed E j.1 a (blockCoreDomainCoordinate d j.2 z) x
            (fderiv ℝ (blockCoreDomainCoordinate d j.2) z v) := by
    funext x
    unfold selectedTermForm
    rw [add_apply, hB₀ v x, seed_sum_apply]
  rw [hf 1, hf Complex.I]
  have hH : ContMDiff (𝓘(ℝ).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞ H₀ := H₀.contMDiff
  have hh := hamiltonian_mdifferentiableAt hH (affineNeckTime d B₀.first z) p
  have hg (v : ℂ) : ∀ j ∈ S, MDifferentiableAt (sphereProductModel (Dart E)) 𝓘(ℝ)
      (fun y ↦ seedWeight d j.1 j.2 z *
        Polygon.selectedSeed E j.1 a (blockCoreDomainCoordinate d j.2 z) y
          (fderiv ℝ (blockCoreDomainCoordinate d j.2) z v)) p := fun j _ ↦
    (seed_mdifferentiableAt (η := Polygon.selectedSeed E j.1 a) (selectedSeed_smooth' a j.1)
      _ _ p).const_smul (seedWeight d j.1 j.2 z)
  refine (abs_poissonBracket_neck_add_sum_le S _ _ hh (hg 1) (hg Complex.I)).trans ?_
  have ht₀ : affineNeckTime d B₀.first z ∈ Icc (0 : ℝ) 1 := by
    rw [affineNeckTime_coordinate]
    exact stripLog_im_mem (by
      rw [sub_im, ofReal_im, sub_zero]; exact outputHalfPlaneCoordinate_im_nonneg d hzs)
  have e1 : ‖(1 : ℂ)‖ = 1 := by simp
  have eI : ‖Complex.I‖ = 1 := by simp
  have hA0 : 0 ≤ A := norm_nonneg _
  have hc0 (j : ℕ × ConsecutiveMarkBlock n) : 0 ≤ coreWeight d j.2 z := coreWeight_nonneg d j.2 z
  -- neck–seed brackets
  have hNS (v : ℂ) (hv : ‖v‖ = 1) (j : ℕ × ConsecutiveMarkBlock n) (hj : j ∈ S) :
      |(sphereProductForm (Dart E)).poissonBracket (fun y ↦ H₀ (affineNeckTime d B₀.first z, y))
        (fun y ↦ seedWeight d j.1 j.2 z *
          Polygon.selectedSeed E j.1 a (blockCoreDomainCoordinate d j.2 z) y
            (fderiv ℝ (blockCoreDomainCoordinate d j.2) z v)) p| ≤
        2 ^ n * P1 * A * coreWeight d j.2 z :=
    neck_seed_bracket_le a d hz p j.1 j.2 hv hP1
      (hb1 B₀ j.1 (Finset.mem_product.mp hj).1 _ ht₀)
  have hSN (v : ℂ) (hv : ‖v‖ = 1) (j : ℕ × ConsecutiveMarkBlock n) (hj : j ∈ S) :
      |(sphereProductForm (Dart E)).poissonBracket
        (fun y ↦ seedWeight d j.1 j.2 z *
          Polygon.selectedSeed E j.1 a (blockCoreDomainCoordinate d j.2 z) y
            (fderiv ℝ (blockCoreDomainCoordinate d j.2) z v))
        (fun y ↦ H₀ (affineNeckTime d B₀.first z, y)) p| ≤
        2 ^ n * P1 * A * coreWeight d j.2 z := by
    rw [← SmoothTwoForm.neg_poissonBracket, abs_neg]
    exact hNS v hv j hj
  -- seed–seed brackets
  have hSS (j : ℕ × ConsecutiveMarkBlock n) (hj : j ∈ S) (k : ℕ × ConsecutiveMarkBlock n)
      (hk : k ∈ S) :
      |(sphereProductForm (Dart E)).poissonBracket
        (fun y ↦ seedWeight d j.1 j.2 z *
          Polygon.selectedSeed E j.1 a (blockCoreDomainCoordinate d j.2 z) y
            (fderiv ℝ (blockCoreDomainCoordinate d j.2) z 1))
        (fun y ↦ seedWeight d k.1 k.2 z *
          Polygon.selectedSeed E k.1 a (blockCoreDomainCoordinate d k.2 z) y
            (fderiv ℝ (blockCoreDomainCoordinate d k.2) z Complex.I)) p| ≤
        4 ^ n * P2 * A ^ 2 * (coreWeight d j.2 z * coreWeight d k.2 z) :=
    seed_seed_bracket_le a d hz p j.1 k.1 j.2 k.2 e1 eI hP2
      (hb2 j.1 (Finset.mem_product.mp hj).1 k.1 (Finset.mem_product.mp hk).1)
  -- neck coefficients
  have hC (v : ℂ) (hv : ‖v‖ = 1) (j : ℕ × ConsecutiveMarkBlock n) :
      |blockMask (finiteCoordinate d) B₀ (outputHalfPlaneCoordinate d z) *
          fderiv ℝ (affineNeckTime d B₀.first) z v| * coreWeight d j.2 z ≤
        A * coreWeight d j.2 z ^ 2 := neck_coeff_mul_coreWeight_le d hz B₀ j.2 hv
  set Q := ∑ j ∈ S, coreWeight d j.2 z ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hterm (v : ℂ) (hv : ‖v‖ = 1) (F : ℕ × ConsecutiveMarkBlock n → ℝ)
      (hF : ∀ j ∈ S, F j ≤ 2 ^ n * P1 * A * coreWeight d j.2 z) :
      |blockMask (finiteCoordinate d) B₀ (outputHalfPlaneCoordinate d z) *
          fderiv ℝ (affineNeckTime d B₀.first) z v| * ∑ j ∈ S, F j ≤ 2 ^ n * P1 * A ^ 2 * Q :=
    sum_bound_aux S (abs_nonneg _) (by positivity) hF (fun j ↦ hC v hv j)
  have h1 := hterm 1 e1 _ (fun j hj ↦ hNS Complex.I eI j hj)
  have h2 := hterm Complex.I eI _ (fun j hj ↦ hSN 1 e1 j hj)
  have h3 : ∑ j ∈ S, ∑ k ∈ S, |(sphereProductForm (Dart E)).poissonBracket
        (fun y ↦ seedWeight d j.1 j.2 z *
          Polygon.selectedSeed E j.1 a (blockCoreDomainCoordinate d j.2 z) y
            (fderiv ℝ (blockCoreDomainCoordinate d j.2) z 1))
        (fun y ↦ seedWeight d k.1 k.2 z *
          Polygon.selectedSeed E k.1 a (blockCoreDomainCoordinate d k.2 z) y
            (fderiv ℝ (blockCoreDomainCoordinate d k.2) z Complex.I)) p| ≤
      4 ^ n * P2 * A ^ 2 * (S.card * Q) :=
    double_sum_bound_aux S (by positivity) hSS
  have hQle : Q ≤ n * ∑ B : ConsecutiveMarkBlock n, coreWeight d B z ^ 2 :=
    sum_product_snd_le n (fun B ↦ coreWeight d B z ^ 2) (fun B ↦ sq_nonneg _)
  have hsum : ∑ B : ConsecutiveMarkBlock n, coreWeight d B z ^ 2 =
      ∑ B : ConsecutiveMarkBlock n,
        coreIndicator (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) /
          B.width (finiteCoordinate d) ^ 2 :=
    Finset.sum_congr rfl fun B _ ↦ coreWeight_sq d B z
  refine (final_poisson_aux (by positivity) (by positivity) hP1 hP2 hQ0
    h1 h2 h3 hQle (Nat.cast_nonneg _)
    (card_product_le n)).trans_eq ?_
  rw [hsum]

end JainFirst.Unconditional.Extraction.EnergyArea
