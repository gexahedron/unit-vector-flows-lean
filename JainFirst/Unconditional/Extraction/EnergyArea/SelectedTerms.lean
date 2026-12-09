module

public import JainFirst.Unconditional.Extraction.EnergyArea.CurvatureTerms
public import JainFirst.Unconditional.Extraction.EnergyArea.HalfPlaneJacobian
public import JainFirst.Unconditional.Extraction.EnergyArea.SeedBounds
public import JainFirst.Unconditional.Extraction.EnergyArea.ThinCurvature
public import JainFirst.NativeInterface.V2.AffineCylindricalSourceFrame
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockSeedHamiltonian
import all JainFirst.Floer.ConsecutiveBlockInteriorHamiltonian
import all JainFirst.Floer.ConsecutiveBlockHamiltonians
import all JainFirst.Unconditional.Polygon.Spec.SelectedPair

/-!
# The selected one-form as neck terms plus seed terms, and its exterior derivative

Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, §8g and §9i: for the selected geometry
`Polygon.selectedGeometry G φ a` at a stable arity `n ≥ 2` the perturbation one-form is
(`selectedGeometry_form_eq_terms`)

`K = Σ_B β_B · H_B(τ_B, ·) dτ_B + Σ_{r ∈ [2, n]} Σ_B φ_{r,B} · ζ_B^* η_r`

(block masks `β_B` times the strip data of the blocks, and the seed fields `η_r` pulled back by the
core coordinates `ζ_B`, with weights `φ_{r,B} = F · s_{r,B} · E_B · b(ζ_B)`). Its exterior derivative
at a point of the open disc is bounded by `‖dw‖²` times the curvature density of the marks
(`selectedForm_hasFDerivAt_alt_le`), with constants depending only on the arity, the labels and the
seed parameter: the neck terms contribute `H_B · dβ_B ∧ dτ_B`, supported on the transition annuli,
and the seed terms contribute on the core discs.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.NativeInterface.V2.MarkedAffineSplice

local notation "Λ" => V5.Native.HamiltonianSeedParameters
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Mₛ" => (Dart E → UnitSphere)

/-- The neck term `β_B · H_B(τ_B, ·) dτ_B` of a block. -/
@[expose] def neckTerm {n : ℕ} (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    (B : ConsecutiveMarkBlock n) (z : ℂ) (x : Mₛ) : ℂ →L[ℝ] ℝ :=
  blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) •
    ((blockPairData (Polygon.selectedPair G φ) X B).hamiltonian (affineNeckTime d B.first z, x) •
      fderiv ℝ (affineNeckTime d B.first) z)

/-- The weight `F · s_{r,B} · E_B · b(ζ_B)` of a seed term. -/
@[expose] def seedWeight {n : ℕ} (d : PolygonDomain n) (r : ℕ) (B : ConsecutiveMarkBlock n)
    (z : ℂ) : ℝ :=
  blockFreeWeight (finiteCoordinate d) (outputHalfPlaneCoordinate d z) *
    (blockSeedSelector r (finiteCoordinate d) B *
      blockExteriorWeight (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) *
      blockCoreBump (blockCoreDomainCoordinate d B z))

/-- The seed term `φ_{r,B} · ζ_B^* η_r` of a block. -/
@[expose] def seedTerm (a : Λ) {n : ℕ} (d : PolygonDomain n) (r : ℕ) (B : ConsecutiveMarkBlock n)
    (z : ℂ) (x : Mₛ) : ℂ →L[ℝ] ℝ :=
  seedWeight d r B z • (Polygon.selectedSeed E r a (blockCoreDomainCoordinate d B z) x).comp
    (fderiv ℝ (blockCoreDomainCoordinate d B) z)

/-- The selected one-form as the sum of its neck terms and its seed terms. -/
@[expose] def selectedTermForm (a : Λ) {n : ℕ} (X : Fin (n + 1) → Option V2.Label)
    (d : PolygonDomain n) (z : ℂ) (x : Mₛ) : ℂ →L[ℝ] ℝ :=
  (∑ B : ConsecutiveMarkBlock n, neckTerm G φ X d B z x) +
    ∑ r ∈ Finset.Icc 2 n, ∑ B : ConsecutiveMarkBlock n, seedTerm a d r B z x

/-- **The selected one-form, term by term.** -/
theorem selectedGeometry_form_eq_terms (a : Λ) {n : ℕ} (hn : 2 ≤ n)
    (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) {z : ℂ} (hz : z ∈ d.surface)
    (x : Mₛ) :
    ((Polygon.selectedGeometry G φ a).polygonData n X d).hamiltonianForm z x =
      selectedTermForm G φ a X d z x := by
  rw [Perturbation.selectedGeometry_form G φ a X d z x, Polygon.selectedBlockGeometry,
    blockFloerGeometry_form d hn _ X _ _ _ hz x]
  unfold selectedTermForm
  congr 1
  unfold blockSeedFamilyHamiltonian
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  unfold blockSeedHamiltonian seedTerm seedWeight
  simp only [Finset.smul_sum, smul_smul]

/-! ### Exterior derivative of the neck terms -/

variable {n : ℕ}

theorem outputHalfPlaneCoordinate_hasFDerivAt' (d : PolygonDomain n) {z : ℂ}
    (hz : z ∈ openDisc) :
    HasFDerivAt (outputHalfPlaneCoordinate d) (fderiv ℝ (outputHalfPlaneCoordinate d) z) z :=
  (hasFDerivAt_outputHalfPlaneCoordinate d hz).differentiableAt.hasFDerivAt

theorem affineNeckTime_eq_neckTimeW (d : PolygonDomain n) (i : Fin n) :
    affineNeckTime d i = fun z ↦ neckTimeW (finiteCoordinate d i) (outputHalfPlaneCoordinate d z) :=
  funext fun z ↦ affineNeckTime_coordinate d i z

/-- **Neck terms.** The exterior derivative of the neck term of a block is at most
`(2 Hmax maskSlope / π) ‖dw‖² · annuli / r²` in the half-plane coordinate. -/
theorem neckTerm_alt_le (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) {z : ℂ}
    (hz : z ∈ openDisc) (p : Mₛ) (B : ConsecutiveMarkBlock n) {Hmax : ℝ}
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      |(blockPairData (Polygon.selectedPair G φ) X B).hamiltonian (t, x)| ≤ Hmax) :
    ∃ T, HasFDerivAt (fun z' ↦ neckTerm G φ X d B z' p) T z ∧
      |alt T| ≤ 2 * Hmax * maskSlope / Real.pi *
        ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ ^ 2 *
        (blockAnnuli (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) /
          ‖outputHalfPlaneCoordinate d z - finiteCoordinate d B.first‖ ^ 2) := by
  set y := finiteCoordinate d
  set W := outputHalfPlaneCoordinate d
  set w := W z
  set A := fderiv ℝ W z
  set Hf := (blockPairData (Polygon.selectedPair G φ) X B).hamiltonian
  have hzs := openDisc_mem_surface d hz
  have hy := coordinate_strictMono d
  have hwne : w ≠ (y B.first : ℂ) := outputHalfPlaneCoordinate_ne_mark d hzs B.first
  have him : 0 ≤ w.im := outputHalfPlaneCoordinate_im_nonneg d hzs
  obtain ⟨β', hβ, hβb⟩ := blockMask_hasFDerivAt hy B hwne
  obtain ⟨t', ht, htb⟩ := neckTimeW_hasFDerivAt (c := (y B.first : ℂ)) (ofReal_im _) him hwne
  have hτ : ContDiffAt ℝ 2 (affineNeckTime d B.first) z :=
    (UnaryStrip.unaryTime_contDiffAt _ (surface_subset_affineNeck d B.first hzs)).of_le (by simp)
  have hHs : ContMDiff (𝓘(ℝ).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞ Hf := Hf.contMDiff
  have hh : DifferentiableAt ℝ (fun t ↦ Hf (t, p)) (affineNeckTime d B.first z) := by
    have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ ↦ Hf (t, p)) :=
      hHs.comp (contMDiff_id.prodMk contMDiff_const)
    exact (hc.mdifferentiable (by simp) _).differentiableAt
  obtain ⟨T, hT, hb⟩ := neckTerm_alt_le_of_comp (outputHalfPlaneCoordinate_hasFDerivAt' d hz) hβ ht
    (affineNeckTime_eq_neckTimeW d B.first) hτ hh
  refine ⟨T, hT, hb.trans ?_⟩
  -- the time lies in `[0, 1]`
  have hτ01 : affineNeckTime d B.first z ∈ Icc (0 : ℝ) 1 := by
    rw [affineNeckTime_coordinate]
    exact stripLog_im_mem (by rw [sub_im, ofReal_im, sub_zero]; exact him)
  have hHz := hH _ hτ01 p
  have hR : 0 < ‖w - y B.first‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwne)
  have hM := maskSlope_nonneg
  have hA0 := blockAnnuli_nonneg y B w
  have hHm : 0 ≤ Hmax := (abs_nonneg _).trans hHz
  calc 2 * |Hf (affineNeckTime d B.first z, p)| * ‖β'‖ * ‖t'‖ * ‖A‖ ^ 2
      ≤ 2 * Hmax * (maskSlope * blockAnnuli y B w / ‖w - y B.first‖) *
          (1 / (Real.pi * ‖w - y B.first‖)) * ‖A‖ ^ 2 := by
        gcongr
    _ = 2 * Hmax * maskSlope / Real.pi * ‖A‖ ^ 2 *
          (blockAnnuli y B w / ‖w - y B.first‖ ^ 2) := by
        field_simp

/-! ### Exterior derivative of the seed terms -/

theorem blockCoreDomainCoordinate_eq' (d : PolygonDomain n) (B : ConsecutiveMarkBlock n) :
    blockCoreDomainCoordinate d B = fun z' ↦
      (outputHalfPlaneCoordinate d z' - finiteCoordinate d B.first) /
        (B.width (finiteCoordinate d) : ℂ) := by
  funext z'
  unfold blockCoreDomainCoordinate
  exact blockCoreCoordinate_eq _ _ _

theorem blockCoreDomainCoordinate_apply (d : PolygonDomain n) (B : ConsecutiveMarkBlock n)
    (z : ℂ) :
    blockCoreDomainCoordinate d B z =
      blockCoreCoordinate (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) := by
  unfold blockCoreDomainCoordinate; rfl

theorem seedWeight_eq_comp (d : PolygonDomain n) (r : ℕ) (B : ConsecutiveMarkBlock n) :
    seedWeight d r B = fun z ↦ (fun v ↦ blockFreeWeight (finiteCoordinate d) v *
      (blockSeedSelector r (finiteCoordinate d) B * blockExteriorWeight (finiteCoordinate d) B v *
        blockCoreBump (blockCoreCoordinate (finiteCoordinate d) B v)))
      (outputHalfPlaneCoordinate d z) := by
  funext z
  unfold seedWeight
  rw [blockCoreDomainCoordinate_apply]

theorem selectedSeed_smooth' (a : Λ) (r : ℕ) :
    ContMDiff (𝓘(ℝ, ℂ).prod (sphereProductModel (Dart E))) 𝓘(ℝ, ℂ →L[ℝ] ℝ) ∞
      (fun q : ℂ × Mₛ ↦ Polygon.selectedSeed E r a q.1 q.2) :=
  (Polygon.selectedSeedCoefficient_smooth E r).clm_apply contMDiff_const

theorem seedWeight_hasFDerivAt_disc (d : PolygonDomain n) {z : ℂ} (hz : z ∈ openDisc) (r : ℕ)
    (B : ConsecutiveMarkBlock n) :
    ∃ φ' : ℂ →L[ℝ] ℝ, HasFDerivAt (seedWeight d r B) φ' z ∧
      ‖φ'‖ ≤ 2 ^ n * seedSlope n *
          coreIndicator (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) /
          B.width (finiteCoordinate d) * ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ ∧
      |seedWeight d r B z| ≤
        2 ^ n * coreIndicator (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) := by
  have hzs := openDisc_mem_surface d hz
  have hy := coordinate_strictMono d
  have hW := outputHalfPlaneCoordinate_hasFDerivAt' d hz
  have hs := blockSeedSelector_mem_Icc r (finiteCoordinate d) B
  obtain ⟨φw', hφw, hφwb⟩ := seedWeight_hasFDerivAt hy B hs.1
    (fun i ↦ outputHalfPlaneCoordinate_ne_mark d hzs i)
  have hci := coreIndicator_nonneg (finiteCoordinate d) B (outputHalfPlaneCoordinate d z)
  have hS := seedSlope_nonneg n
  refine ⟨φw'.comp (fderiv ℝ (outputHalfPlaneCoordinate d) z), ?_, ?_, ?_⟩
  · rw [seedWeight_eq_comp]; exact hφw.comp z hW
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    gcongr
    refine hφwb.trans (div_le_div_of_nonneg_right ?_ (B.width_nonneg hy.monotone))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs.2 hS) hci
  · have h := seedWeight_abs_le (finiteCoordinate d) B hs.1 (outputHalfPlaneCoordinate d z)
    have he : seedWeight d r B z = blockFreeWeight (finiteCoordinate d) (outputHalfPlaneCoordinate d z) *
        (blockSeedSelector r (finiteCoordinate d) B *
          blockExteriorWeight (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) *
          blockCoreBump (blockCoreCoordinate (finiteCoordinate d) B (outputHalfPlaneCoordinate d z))) := by
      rw [seedWeight_eq_comp]
    rw [he]
    exact h.trans (by gcongr; exact hs.2)

/-- **Seed terms.** The exterior derivative of the seed term `(r, B)` is at most
`κ ‖dw‖² · 1[core disc] / width²` with `κ = 2·2ⁿ·(seedSlope n + 1)·Cη`. -/
theorem seedTerm_alt_le (a : Λ) (d : PolygonDomain n) {z : ℂ} (hz : z ∈ openDisc) (p : Mₛ)
    (r : ℕ) (B : ConsecutiveMarkBlock n) {Cη : ℝ}
    (hη : ∀ ζ ∈ coreDisc, ∀ x, ‖Polygon.selectedSeed E r a ζ x‖ ≤ Cη ∧
      ‖fderiv ℝ (fun ζ ↦ Polygon.selectedSeed E r a ζ x) ζ‖ ≤ Cη) :
    ∃ T, HasFDerivAt (fun z' ↦ seedTerm a d r B z' p) T z ∧
      |alt T| ≤ 2 * 2 ^ n * (seedSlope n + 1) * Cη *
        ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ ^ 2 *
        (coreIndicator (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) /
          B.width (finiteCoordinate d) ^ 2) := by
  have hzs := openDisc_mem_surface d hz
  have hy := coordinate_strictMono d
  have hW := outputHalfPlaneCoordinate_hasFDerivAt' d hz
  have hW2 : ContDiffAt ℝ 2 (outputHalfPlaneCoordinate d) z :=
    (outputHalfPlaneCoordinate_contDiffAt d hzs).of_le (by simp)
  have hWb := B.width_nonneg hy.monotone
  obtain ⟨φ', hφ, hφ'n, hφz⟩ := seedWeight_hasFDerivAt_disc d hz r B
  have hηd : DifferentiableAt ℝ (fun ζ ↦ Polygon.selectedSeed E r a ζ p)
      (blockCoreDomainCoordinate d B z) :=
    seed_differentiableAt (η := Polygon.selectedSeed E r a) (selectedSeed_smooth' a r) p _
  obtain ⟨T, hT, hb⟩ := seedTerm_alt_le_of_comp hW hW2 (finiteCoordinate d B.first)
    (B.width (finiteCoordinate d)) hWb (blockCoreDomainCoordinate_eq' d B) hφ hηd
  refine ⟨T, hT, hb.trans ?_⟩
  have hS := seedSlope_nonneg n
  have hA := norm_nonneg (fderiv ℝ (outputHalfPlaneCoordinate d) z)
  by_cases hin : blockCoreCoordinate (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) ∈
      closedBall Complex.I (1 / 4)
  · have hci : coreIndicator (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = 1 := by
      unfold coreIndicator; rw [indicator_of_mem hin, Pi.one_apply]
    rw [hci] at hφ'n hφz
    have hin' : blockCoreDomainCoordinate d B z ∈ coreDisc := by
      rw [blockCoreDomainCoordinate_apply]; exact hin
    obtain ⟨hη1, hη2⟩ := hη _ hin' p
    have hC : 0 ≤ Cη := (norm_nonneg _).trans hη1
    rw [hci]
    calc 2 * ‖φ'‖ * ‖Polygon.selectedSeed E r a (blockCoreDomainCoordinate d B z) p‖ *
          (‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ / B.width (finiteCoordinate d)) +
          2 * |seedWeight d r B z| *
            ‖fderiv ℝ (fun ζ ↦ Polygon.selectedSeed E r a ζ p) (blockCoreDomainCoordinate d B z)‖ *
            (‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ / B.width (finiteCoordinate d)) ^ 2
        ≤ 2 * (2 ^ n * seedSlope n * 1 / B.width (finiteCoordinate d) *
            ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖) * Cη *
            (‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ / B.width (finiteCoordinate d)) +
          2 * (2 ^ n * 1) * Cη *
            (‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ / B.width (finiteCoordinate d)) ^ 2 := by
          gcongr
      _ = 2 * 2 ^ n * (seedSlope n + 1) * Cη * ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ ^ 2 *
            (1 / B.width (finiteCoordinate d) ^ 2) := by
          ring
  · have hci : coreIndicator (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = 0 := by
      unfold coreIndicator; rw [indicator_of_notMem hin]
    rw [hci, mul_zero, zero_div, zero_mul] at hφ'n
    rw [hci, mul_zero] at hφz
    have h1 : ‖φ'‖ = 0 := le_antisymm hφ'n (norm_nonneg _)
    have h2 : |seedWeight d r B z| = 0 := le_antisymm hφz (abs_nonneg _)
    rw [h1, h2, hci]
    simp

/-! ### The whole one-form -/

/-- **Exterior derivative of the selected one-form.** At a point of the open disc, the
derivative of `z' ↦ K(z', p)` exists and its alternating part is bounded by `‖dw‖²` times the
annulus and core-disc densities, with constants `κN`, `κS` depending only on the bounds of the
strip Hamiltonians and seed fields. -/
theorem selectedForm_hasFDerivAt_alt_le (a : Λ) (X : Fin (n + 1) → Option V2.Label)
    (d : PolygonDomain n) {z : ℂ} (hz : z ∈ openDisc) (p : Mₛ) {Hmax Cη : ℝ} (hC : 0 ≤ Cη)
    (hH : ∀ B : ConsecutiveMarkBlock n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      |(blockPairData (Polygon.selectedPair G φ) X B).hamiltonian (t, x)| ≤ Hmax)
    (hη : ∀ r ∈ Finset.Icc 2 n, ∀ ζ ∈ coreDisc, ∀ x, ‖Polygon.selectedSeed E r a ζ x‖ ≤ Cη ∧
      ‖fderiv ℝ (fun ζ ↦ Polygon.selectedSeed E r a ζ x) ζ‖ ≤ Cη) :
    ∃ T, HasFDerivAt (fun z' ↦ selectedTermForm G φ a X d z' p) T z ∧
      |alt T| ≤ 2 * Hmax * maskSlope / Real.pi *
          ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ ^ 2 *
          ∑ B : ConsecutiveMarkBlock n,
            blockAnnuli (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) /
              ‖outputHalfPlaneCoordinate d z - finiteCoordinate d B.first‖ ^ 2 +
        n * (2 * 2 ^ n * (seedSlope n + 1) * Cη) *
          ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ ^ 2 *
          ∑ B : ConsecutiveMarkBlock n,
            coreIndicator (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) /
              B.width (finiteCoordinate d) ^ 2 := by
  classical
  choose TN hTN hTNb using fun B : ConsecutiveMarkBlock n ↦ neckTerm_alt_le G φ X d hz p B (hH B)
  choose TS hTS hTSb using fun (r : Finset.Icc 2 n) (B : ConsecutiveMarkBlock n) ↦
    seedTerm_alt_le a d hz p r B (hη r r.2)
  have hN : HasFDerivAt (fun z' ↦ ∑ B : ConsecutiveMarkBlock n, neckTerm G φ X d B z' p)
      (∑ B : ConsecutiveMarkBlock n, TN B) z :=
    HasFDerivAt.fun_sum fun B _ ↦ hTN B
  have hS : HasFDerivAt (fun z' ↦ ∑ r ∈ Finset.Icc 2 n, ∑ B : ConsecutiveMarkBlock n,
      seedTerm a d r B z' p) (∑ r : Finset.Icc 2 n, ∑ B : ConsecutiveMarkBlock n, TS r B) z := by
    have h := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Finset.Icc 2 n)))
      (A := fun r z' ↦ ∑ B : ConsecutiveMarkBlock n, seedTerm a d r B z' p)
      (A' := fun r ↦ ∑ B : ConsecutiveMarkBlock n, TS r B) (x := z)
      fun r _ ↦ HasFDerivAt.fun_sum fun B _ ↦ hTS r B
    have he : (fun z' ↦ ∑ r ∈ Finset.Icc 2 n, ∑ B : ConsecutiveMarkBlock n, seedTerm a d r B z' p) =
        fun z' ↦ ∑ r : Finset.Icc 2 n, ∑ B : ConsecutiveMarkBlock n, seedTerm a d (r : ℕ) B z' p := by
      funext z'
      exact (Finset.sum_coe_sort (Finset.Icc 2 n)
        (fun r ↦ ∑ B : ConsecutiveMarkBlock n, seedTerm a d r B z' p)).symm
    rw [he]; exact h
  have hsum : (fun z' ↦ selectedTermForm G φ a X d z' p) =
      fun z' ↦ (∑ B : ConsecutiveMarkBlock n, neckTerm G φ X d B z' p) +
        ∑ r ∈ Finset.Icc 2 n, ∑ B : ConsecutiveMarkBlock n, seedTerm a d r B z' p := by
    funext z'
    unfold selectedTermForm
    rfl
  refine ⟨(∑ B : ConsecutiveMarkBlock n, TN B) +
    ∑ r : Finset.Icc 2 n, ∑ B : ConsecutiveMarkBlock n, TS r B, ?_, ?_⟩
  · rw [hsum]; exact hN.add hS
  rw [alt_add, alt_sum]
  simp only [alt_sum]
  set A := fderiv ℝ (outputHalfPlaneCoordinate d) z
  set w := outputHalfPlaneCoordinate d z
  set y := finiteCoordinate d
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun B _ ↦ hTNb B
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r : Finset.Icc 2 n, |∑ B : ConsecutiveMarkBlock n, alt (TS r B)|
        ≤ ∑ _r : Finset.Icc 2 n, (2 * 2 ^ n * (seedSlope n + 1) * Cη) * ‖A‖ ^ 2 *
            ∑ B : ConsecutiveMarkBlock n, coreIndicator y B w / B.width y ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun B _ ↦ hTSb r B
      _ ≤ n * (2 * 2 ^ n * (seedSlope n + 1) * Cη) * ‖A‖ ^ 2 *
            ∑ B : ConsecutiveMarkBlock n, coreIndicator y B w / B.width y ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          have hcard : ((Finset.Icc 2 n).card : ℝ) ≤ n := by
            exact_mod_cast (Nat.card_Icc 2 n).le.trans (by omega)
          have hnn : 0 ≤ (2 * 2 ^ n * (seedSlope n + 1) * Cη) * ‖A‖ ^ 2 *
              ∑ B : ConsecutiveMarkBlock n, coreIndicator y B w / B.width y ^ 2 := by
            have := seedSlope_nonneg n
            have : 0 ≤ ∑ B : ConsecutiveMarkBlock n, coreIndicator y B w / B.width y ^ 2 :=
              Finset.sum_nonneg fun B _ ↦ div_nonneg (coreIndicator_nonneg y B w) (sq_nonneg _)
            positivity
          nlinarith

end JainFirst.Unconditional.Extraction.EnergyArea
