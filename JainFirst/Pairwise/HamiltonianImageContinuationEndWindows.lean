module

public import JainFirst.Pairwise.HamiltonianImageContinuationRoundTrip
public import JainFirst.Pairwise.HamiltonianImageContinuationChartCompactness
public import JainFirst.Floer.CompactStripShift
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.ContinuationCore
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Exact ordinary Floer windows at escaping continuation ends

The original continuation strips can be translated on arbitrary bounded
source windows without choosing a limit. On each window which lies in a
literal cylindrical end after shifting, the translated maps solve the
ordinary strip equation with the specified end datum. Their ordinary energy
is exactly the original native mass on the translated window. This is the
input for extracting ordinary ends and does not assume a break or any
compactified continuation moduli space.
-/

@[expose] public noncomputable section

open Bundle Filter Function MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- Both actual coefficients match the ordinary strip datum on the prescribed
source interval, at every transverse time and every target point. -/
structure ContinuationData.ExactOnStripData (D : ContinuationData form) (P : StripData form)
    (A : Set ℝ) : Prop where
  hamiltonian : ∀ s ∈ A, ∀ t x, D.hamiltonian ((s, t), x) = P.hamiltonian (t, x)
  complexStructure : ∀ s ∈ A, ∀ t x,
    D.complexStructure.tangentEndomorphism ((s, t), x) =
      P.complexStructure.tangentEndomorphism (t, x)

private theorem stripMap_compactStripShift_add (a : ℝ)
    (u : C(ChordInterval × ChordInterval, M)) :
    stripMap (compactStripShift a u) = (stripMap u) ∘ (fun z : R2 ↦ z + (a, 0)) := by
  funext z
  rw [stripMap_compactStripShift, comp_apply]
  exact congrArg (stripMap u) (Prod.ext rfl (add_zero z.2).symm)

/-- The actual translated compactified map is smooth on the closed strip. -/
theorem ContinuationStrip.compactStripShift_smooth
    (u : ContinuationStrip D lower upper input output) (a : ℝ) :
    ContMDiffOn S I ∞ (stripMap (compactStripShift a u.map)) closedStrip := by
  rw [stripMap_compactStripShift_add]
  have hs : ContDiff ℝ ∞ (fun z : R2 ↦ z + (a, 0)) := contDiff_id.add contDiff_const
  exact u.smooth.comp hs.contMDiff.contMDiffOn (fun z hz ↦ by
    change z.2 + 0 ∈ Icc (0 : ℝ) 1
    rw [add_zero]
    exact hz)

private theorem ContinuationStrip.compactStripShift_mfderiv
    (u : ContinuationStrip D lower upper input output) (a : ℝ) (z : R2) (hz : z ∈ openStrip) :
    (mfderiv S I (stripMap (compactStripShift a u.map)) z : R2 →L[ℝ] E) =
      mfderiv S I (stripMap u.map) (z + (a, 0)) := by
  let s : R2 → R2 := fun w ↦ w + (a, 0)
  have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hz' : s z ∈ openStrip := by
    change z.2 + 0 ∈ Ioo (0 : ℝ) 1
    rw [add_zero]
    exact hz
  have hn : closedStrip ∈ 𝓝 (s z) := mem_of_superset (hopen.mem_nhds hz')
    (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hu := (u.smooth.contMDiffAt hn).mdifferentiableAt (by simp)
  have hs : HasMFDerivAt S S s z (ContinuousLinearMap.id ℝ R2) :=
    ((hasFDerivAt_id z).add_const (a, 0)).hasMFDerivAt
  rw [stripMap_compactStripShift_add]
  exact (hu.hasMFDerivAt.comp z hs).mfderiv.trans (ContinuousLinearMap.comp_id _)

private theorem ContinuationStrip.compactStripShift_timeDerivative
    (u : ContinuationStrip D lower upper input output) {P : StripData form} {A : Set ℝ}
    (hD : D.ExactOnStripData P A) (a : ℝ) (z : R2) (hz : z ∈ openStrip) (hza : z.1 + a ∈ A) :
    (stripTimeDerivative P (compactStripShift a u.map) z : E) =
      continuationTimeDerivative D u.map (z + (a, 0)) := by
  let x := stripMap u.map (z + (a, 0))
  have hs : z + (a, 0) = (z.1 + a, z.2) := Prod.ext rfl (add_zero _)
  have heq : (fun y ↦ D.hamiltonian (z + (a, 0), y)) = (fun y ↦ P.hamiltonian (z.2, y)) := by
    rw [hs]
    exact funext fun y ↦ hD.hamiltonian (z.1 + a) hza z.2 y
  let d (m : C(ChordInterval × ChordInterval, M)) (w : R2) : R2 →L[ℝ] E :=
    mfderiv S I (stripMap m) w
  have hd : d (compactStripShift a u.map) z = d u.map (z + (a, 0)) :=
    u.compactStripShift_mfderiv a z hz
  let X (g : M → ℝ) (y : M) : E := form.hamiltonianVectorField g y
  change d (compactStripShift a u.map) z (0, 1) -
      X (fun y ↦ P.hamiltonian (z.2, y)) (stripMap (compactStripShift a u.map) z) =
    d u.map (z + (a, 0)) (0, 1) - X (fun y ↦ D.hamiltonian (z + (a, 0), y)) x
  rw [hd, heq, stripMap_compactStripShift_add]
  rfl

/-- The actual shifted map in a cylindrical window satisfies the ordinary
equation before any subsequence or convergence assumption. -/
theorem ContinuationStrip.compactStripShift_equation_onEnd
    (u : ContinuationStrip D lower upper input output) {P : StripData form} {A : Set ℝ}
    (hD : D.ExactOnStripData P A) (a : ℝ) (z : R2) (hz : z ∈ openStrip) (hza : z.1 + a ∈ A) :
    mfderiv S I (stripMap (compactStripShift a u.map)) z (1, 0) +
      P.complexStructure.tangentEndomorphism (z.2, stripMap (compactStripShift a u.map) z)
        (stripTimeDerivative P (compactStripShift a u.map) z) = 0 := by
  let x := stripMap u.map (z + (a, 0))
  let d (m : C(ChordInterval × ChordInterval, M)) (w : R2) : R2 →L[ℝ] E :=
    mfderiv S I (stripMap m) w
  have hd : d (compactStripShift a u.map) z = d u.map (z + (a, 0)) :=
    u.compactStripShift_mfderiv a z hz
  have hdt := u.compactStripShift_timeDerivative hD a z hz hza
  let J (t : ℝ) (y : M) : E →L[ℝ] E := P.complexStructure.tangentEndomorphism (t, y)
  let J' (w : R2) (y : M) : E →L[ℝ] E := D.complexStructure.tangentEndomorphism (w, y)
  have hs : z + (a, 0) = (z.1 + a, z.2) := Prod.ext rfl (add_zero _)
  have hJ : J' (z + (a, 0)) x = J z.2 x := by
    rw [hs]
    exact hD.complexStructure (z.1 + a) hza z.2 x
  have hzs : z + (a, 0) ∈ openStrip := by
    change z.2 + 0 ∈ Ioo (0 : ℝ) 1
    rw [add_zero]
    exact hz
  change d (compactStripShift a u.map) z (1, 0) +
    J z.2 (stripMap (compactStripShift a u.map) z)
      (stripTimeDerivative P (compactStripShift a u.map) z) = (0 : E)
  rw [hdt, hd, stripMap_compactStripShift_add]
  change d u.map (z + (a, 0)) (1, 0) + J z.2 x
    (continuationTimeDerivative D u.map (z + (a, 0))) = 0
  rw [← hJ]
  exact u.equation _ hzs

/-- In a translated end window, the actual ordinary energy density is the
original continuation density at the translated source point. -/
theorem ContinuationStrip.compactStripShift_density_onEnd
    (u : ContinuationStrip D lower upper input output) {P : StripData form} {A : Set ℝ}
    (hD : D.ExactOnStripData P A) (a : ℝ) (z : R2) (hz : z ∈ openStrip) (hza : z.1 + a ∈ A) :
    stripDensity P (compactStripShift a u.map) z = continuationDensity D u.map (z + (a, 0)) := by
  let d (m : C(ChordInterval × ChordInterval, M)) (w : R2) : R2 →L[ℝ] E :=
    mfderiv S I (stripMap m) w
  have hd : d (compactStripShift a u.map) z = d u.map (z + (a, 0)) :=
    u.compactStripShift_mfderiv a z hz
  have hdt := u.compactStripShift_timeDerivative hD a z hz hza
  let f (x : M) (v w : E) := form.eval₂ x v w
  change f (stripMap (compactStripShift a u.map) z) (d (compactStripShift a u.map) z (1, 0))
      (stripTimeDerivative P (compactStripShift a u.map) z) =
    f (stripMap u.map (z + (a, 0))) (d u.map (z + (a, 0)) (1, 0))
      (continuationTimeDerivative D u.map (z + (a, 0)))
  rw [hdt, hd, stripMap_compactStripShift_add]
  rfl

/-- The translated ordinary-window integral is exactly the native source
mass on the corresponding untranslated region. -/
theorem ContinuationStrip.compactStripShift_integral_density_onEnd
    (u : ContinuationStrip D lower upper input output) {P : StripData form} {A : Set ℝ}
    (hD : D.ExactOnStripData P A) (a : ℝ) {W : Set R2} (hW : MeasurableSet W)
    (hWstrip : W ⊆ openStrip) (hWA : ∀ z ∈ W, z.1 + a ∈ A) :
    (∫ z in W, stripDensity P (compactStripShift a u.map) z) =
      ∫ z in (fun w : R2 ↦ w + (a, 0)) '' W, continuationDensity D u.map z := by
  have hV : MeasurePreserving (fun z : R2 ↦ z + (a, 0)) volume volume := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) a).prod
      (MeasurePreserving.id (volume : Measure ℝ))
    rw [← Measure.volume_eq_prod] at h
    convert h using 1
    ext z <;> simp
  rw [hV.setIntegral_image_emb (Homeomorph.addRight (a, 0)).measurableEmbedding]
  exact setIntegral_congr_fun hW fun z hz ↦ u.compactStripShift_density_onEnd hD a z (hWstrip hz) (hWA z hz)

/-- In a translated end window the ordinary energy is bounded by the
original whole continuation strip energy. -/
theorem ContinuationStrip.compactStripShift_integral_density_le_energy
    (u : ContinuationStrip D lower upper input output) {P : StripData form} {A : Set ℝ}
    (hD : D.ExactOnStripData P A) (a : ℝ) {W : Set R2} (hW : MeasurableSet W)
    (hWstrip : W ⊆ openStrip) (hWA : ∀ z ∈ W, z.1 + a ∈ A) :
    (∫ z in W, stripDensity P (compactStripShift a u.map) z) ≤ u.energy := by
  rw [u.compactStripShift_integral_density_onEnd hD a hW hWstrip hWA]
  apply setIntegral_mono_set u.finiteEnergy
  · filter_upwards [openStrip_ae] with z hz
    exact u.density_nonneg hz
  · exact Eventually.of_forall fun w hw ↦ by
      obtain ⟨z, hz, hzw⟩ := hw
      rw [← hzw]
      change z.2 + 0 ∈ Ioo (0 : ℝ) 1
      rw [add_zero]
      exact hWstrip hz

/-- Literal shifting preserves either constant Lagrangian boundary set, with
no analytic trace assumption. -/
theorem ContinuationStrip.compactStripShift_fixedBoundaries
    {L₀ L₁ : Set M} (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output) (a : ℝ) :
    (∀ s, compactStripShift a u.map (s, chordStart) ∈ L₀) ∧
      (∀ s, compactStripShift a u.map (s, chordFinish) ∈ L₁) := by
  constructor
  · intro s
    rw [compactStripShift_apply]
    exact u.atLower _
  · intro s
    rw [compactStripShift_apply]
    exact u.atUpper _

variable [FiniteDimensional ℝ E]

/-- The actual independent-data interpolation has the whole prescribed
negative ordinary interval. -/
theorem cylindricalContinuationBetween_exact_negative (P Q : StripData form) :
    (cylindricalContinuationBetween P Q).ExactOnStripData P (Iic 0) where
  hamiltonian s hs := (cylindricalInterpolation_negative P Q id contDiff_id (s := s) hs).1
  complexStructure s hs := (cylindricalInterpolation_negative P Q id contDiff_id (s := s) hs).2

/-- The actual independent-data interpolation has the whole prescribed
positive ordinary interval. -/
theorem cylindricalContinuationBetween_exact_positive (P Q : StripData form) :
    (cylindricalContinuationBetween P Q).ExactOnStripData Q (Ici 1) where
  hamiltonian s hs := (cylindricalInterpolation_positive P Q id contDiff_id (s := s) hs).1
  complexStructure s hs := (cylindricalInterpolation_positive P Q id contDiff_id (s := s) hs).2

/-- A translated continuation sequence escaping to either end eventually
satisfies that exact ordinary end equation and ordinary energy bound on
each compact source window. No translated level or profile is presumed. -/
theorem eventually_cylindricalContinuationBetween_ordinary_window
    (P Q : StripData form) {ι : Type} {l : Filter ι} (positive : Bool)
    (u : ι → ContinuationStrip (cylindricalContinuationBetween P Q) lower upper input output)
    (a : ι → ℝ) (ha : Tendsto a l (if positive then atTop else atBot))
    {K : Set R2} (hK : IsCompact K) {W : Set R2} (hW : MeasurableSet W)
    (hWK : W ⊆ K) (hWstrip : W ⊆ openStrip) :
    ∀ᶠ n in l,
      let End := if positive then Q else P
      let v := compactStripShift (a n) (u n).map
      (∀ z ∈ W, mfderiv S I (stripMap v) z (1, 0) +
        End.complexStructure.tangentEndomorphism (z.2, stripMap v z)
          (stripTimeDerivative End v z) = 0) ∧
      (∫ z in W, stripDensity End v z) ≤ (u n).energy := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_fst : Continuous (Prod.fst : R2 → ℝ)).continuousOn
  cases positive with
  | false =>
    change Tendsto a l atBot at ha
    filter_upwards [ha.eventually (eventually_le_atBot (-B))] with n hn
    have hWA : ∀ z ∈ W, z.1 + a n ∈ Iic (0 : ℝ) := by
      intro z hz
      have hh := (le_abs_self z.1).trans (by simpa only [Real.norm_eq_abs] using hB z (hWK hz))
      change z.1 + a n ≤ 0
      linarith
    exact ⟨fun z hz ↦ (u n).compactStripShift_equation_onEnd
      (cylindricalContinuationBetween_exact_negative P Q) (a n) z (hWstrip hz) (hWA z hz),
      (u n).compactStripShift_integral_density_le_energy
        (cylindricalContinuationBetween_exact_negative P Q) (a n) hW hWstrip hWA⟩
  | true =>
    change Tendsto a l atTop at ha
    filter_upwards [ha.eventually (eventually_ge_atTop (1 + B))] with n hn
    have hWA : ∀ z ∈ W, z.1 + a n ∈ Ici (1 : ℝ) := by
      intro z hz
      have hh := (neg_abs_le z.1).trans' (neg_le_neg
        (by simpa only [Real.norm_eq_abs] using hB z (hWK hz)))
      change 1 ≤ z.1 + a n
      linarith
    exact ⟨fun z hz ↦ (u n).compactStripShift_equation_onEnd
      (cylindricalContinuationBetween_exact_positive P Q) (a n) z (hWstrip hz) (hWA z hz),
      (u n).compactStripShift_integral_density_le_energy
        (cylindricalContinuationBetween_exact_positive P Q) (a n) hW hWstrip hWA⟩

/-- The round-trip central interval has literally the independent ordinary
datum, and its exterior intervals have literally the original one. -/
theorem cylindricalContinuationRoundTrip_exact_intervals (P Q : StripData form)
    {R : ℝ} (hR : 1 ≤ R) :
    (cylindricalContinuationRoundTrip P Q R).ExactOnStripData Q (Icc (-R) R) ∧
      (cylindricalContinuationRoundTrip P Q R).ExactOnStripData P
        (Iic (-(R + 1)) ∪ Ici (R + 1)) :=
  ⟨⟨fun _ hs ↦ (cylindricalContinuationRoundTrip_inside P Q hR hs).1,
    fun _ hs ↦ (cylindricalContinuationRoundTrip_inside P Q hR hs).2⟩,
    ⟨fun _ hs ↦ (cylindricalContinuationRoundTrip_outside P Q hR hs).1,
      fun _ hs ↦ (cylindricalContinuationRoundTrip_outside P Q hR hs).2⟩⟩

/-- If the centers stay increasingly far from the two round-trip bends,
every compact window eventually has the literal ordinary middle equation
and its energy is bounded by the actual original round-trip energy. -/
theorem eventually_cylindricalContinuationRoundTrip_ordinary_middle_window
    (P Q : StripData form) {ι : Type} {l : Filter ι} (R a : ι → ℝ)
    (u : ∀ n : ι, ContinuationStrip (cylindricalContinuationRoundTrip P Q (R n))
      lower upper input output)
    (ha : Tendsto (fun n ↦ R n - |a n|) l atTop)
    {K : Set R2} (hK : IsCompact K) {W : Set R2} (hW : MeasurableSet W)
    (hWK : W ⊆ K) (hWstrip : W ⊆ openStrip) :
    ∀ᶠ n in l,
      let v := compactStripShift (a n) (u n).map
      (∀ z ∈ W, mfderiv S I (stripMap v) z (1, 0) +
        Q.complexStructure.tangentEndomorphism (z.2, stripMap v z)
          (stripTimeDerivative Q v z) = 0) ∧
      (∫ z in W, stripDensity Q v z) ≤ (u n).energy := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_fst : Continuous (Prod.fst : R2 → ℝ)).continuousOn
  filter_upwards [ha.eventually (eventually_ge_atTop (max 1 B))] with n hn
  have hn₁ : 1 ≤ R n - |a n| := (le_max_left 1 B).trans hn
  have hRn : 1 ≤ R n := by linarith [abs_nonneg (a n)]
  have hWA : ∀ z ∈ W, z.1 + a n ∈ Icc (-R n) (R n) := by
    intro z hz
    have hh : |z.1| ≤ B := by simpa only [Real.norm_eq_abs] using hB z (hWK hz)
    have hBn := (le_max_right 1 B).trans hn
    exact abs_le.1 ((abs_add_le ..).trans (by linarith))
  have hD := (cylindricalContinuationRoundTrip_exact_intervals P Q hRn).1
  exact ⟨fun z hz ↦ (u n).compactStripShift_equation_onEnd hD (a n) z (hWstrip hz) (hWA z hz),
    (u n).compactStripShift_integral_density_le_energy hD (a n) hW hWstrip hWA⟩

end JainFirst.Floer
