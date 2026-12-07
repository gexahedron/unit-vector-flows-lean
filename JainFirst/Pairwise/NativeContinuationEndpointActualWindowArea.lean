module

public import JainFirst.Pairwise.NativeContinuationEndpointActualSewing
public import JainFirst.Pairwise.NativeContinuationEndpointSewnArea
public import JainFirst.Pairwise.NativeContinuationBoundaryCollarArea
import all JainFirst.Pairwise.NativeContinuationBoundaryCollarCore
import all JainFirst.Pairwise.NativeContinuationBoundaryCollarArea
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.StripEnergyClass
import all JainFirst.StripRelativeClassSmooth
import all Mathlib.Basic.Real.Basic

/-!
# Area of the literal common finite window

The globally smooth window used to attach both endpoint caps has exactly
the area of the same original physical strip rectangle plus its actual
added lower band. The proof undoes the explicit transverse flattening and
the affine longitudinal parameter by change of variables, after splitting
the two smooth open halves. It retains the full original map and clock.

The native-product specialization identifies the band integral with the
already constructed `fullArea`. No integrability, finite-window area
identity, or vanishing correction is supplied as a new hypothesis.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer GraphTrace NativeContinuationBoundaryCollar

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => ℝ × ℝ
local notation "P" => 𝓘(ℝ, Point)
local notation "T" => Icc (0 : ℝ) 1
local notation "χ" => Real.smoothTransition

section ChangeOfVariables

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem integral_planeAreaDensity_affine_transition_within
    (form : SmoothTwoForm I M) {F : Point → M} {Ω : Set Point}
    (hF : ContMDiffOn P I ∞ F Ω)
    (hΩ : ∀ s t : ℝ, (s, χ t) ∈ Ω) {a b : ℝ} (hab : a < b) :
    (∫ z in unitSquare,
      planeAreaDensity form.val (fun q ↦ F (a + (b - a) * q.1, χ q.2)) z) =
      ∫ z in Icc a b ×ˢ T,
        form.val (F z) ![mfderivWithin P I F Ω z (1, 0),
          mfderivWithin P I F Ω z (0, 1)] := by
  let ρ : Point → ℝ := fun z ↦
    form.val (F z) ![mfderivWithin P I F Ω z (1, 0),
      mfderivWithin P I F Ω z (0, 1)]
  have hd (r : ℝ) : HasDerivAt (fun x : ℝ ↦ a + (b - a) * x) (b - a) r := by
    simpa only [mul_one] using
      ((hasDerivAt_id r).const_mul (b - a)).const_add a
  have hmono : StrictMonoOn (fun x : ℝ ↦ a + (b - a) * x) T := by
    intro x _ y _ hxy
    simpa only [add_comm] using
      add_lt_add_left (mul_lt_mul_of_pos_left hxy (sub_pos.mpr hab)) a
  have hc := setIntegral_image_prod
    (f := fun x : ℝ ↦ a + (b - a) * x) (h := χ)
    (f' := fun _ ↦ b - a) (h' := deriv χ) (A := T) (B := T)
    measurableSet_Icc measurableSet_Icc
    (fun x _ ↦ (hd x).hasDerivWithinAt)
    (fun t _ ↦ (hasDerivAt_smoothTransition t).hasDerivWithinAt)
    hmono.injOn smoothTransition_strictMonoOn.injOn ρ
  rw [image_Icc_of_monotoneOn zero_le_one (by fun_prop) hmono.monotoneOn,
    image_Icc_of_monotoneOn zero_le_one Real.smoothTransition.continuous.continuousOn
      smoothTransition_strictMonoOn.monotoneOn,
    show a + (b - a) * 0 = a by ring,
    show a + (b - a) * 1 = b by ring,
    Real.smoothTransition.zero, Real.smoothTransition.one] at hc
  change (∫ z in T ×ˢ T,
    planeAreaDensity form.val (fun q ↦ F (a + (b - a) * q.1, χ q.2)) z) =
      ∫ z in Icc a b ×ˢ T, ρ z
  rw [hc]
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun z _ ↦ ?_
  rw [planeAreaDensity_eq_of_eventuallyEq_prod (φ := form.val)
    (Ω := Ω) (k := F) (f := fun x : ℝ ↦ a + (b - a) * x) (h := χ)
    (Eventually.of_forall fun _ ↦ rfl)
    ((hF.mdifferentiableOn (by simp)) _ (hΩ _ _))
    (fun w ↦ hΩ _ _) (hd z.1) (hasDerivAt_smoothTransition z.2),
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hab.le)
      (deriv_smoothTransition_nonneg _))]

/-- The affine finite window and the same transverse flattening preserve
the full physical strip area. Closed-strip smoothness suffices. -/
theorem integral_planeAreaDensity_affine_transition_on_strip
    (form : SmoothTwoForm I M) {F : Point → M}
    (hF : ContMDiffOn P I ∞ F ((univ : Set ℝ) ×ˢ T))
    {a b : ℝ} (hab : a < b) :
    (∫ z in unitSquare,
      planeAreaDensity form.val (fun q ↦ F (a + (b - a) * q.1, χ q.2)) z) =
      ∫ z in Icc a b ×ˢ T, stripSymplecticAreaDensity form F z :=
  integral_planeAreaDensity_affine_transition_within form hF
    (fun _ _ ↦ ⟨mem_univ _, Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩) hab

/-- For a globally smooth band, the same change of variables reads the
ordinary full-product density on the original physical rectangle. -/
theorem integral_planeAreaDensity_affine_transition
    (form : SmoothTwoForm I M) {F : Point → M}
    (hF : ContMDiff P I ∞ F) {a b : ℝ} (hab : a < b) :
    (∫ z in unitSquare,
      planeAreaDensity form.val (fun q ↦ F (a + (b - a) * q.1, χ q.2)) z) =
      ∫ z in Icc a b ×ˢ T, planeAreaDensity form.val F z := by
  simpa only [mfderivWithin_univ, planeAreaDensity] using
    integral_planeAreaDensity_affine_transition_within form hF.contMDiffOn
      (fun _ _ ↦ mem_univ _) hab

end ChangeOfVariables

section ActualWindow

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))

variable {form : SmoothTwoForm
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {D : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (ι → UnitSphere))}

/-- Exact area of the same common finite window: the original physical
strip rectangle plus the actual adjoined lower collar. Every compact
coordinate and the original physical clock is retained. -/
theorem integral_planeAreaDensity_actualSewnWindow
    {clock : ChordInterval → ℝ}
    (hclock : ContDiff ℝ ∞ (fun s : ℝ ↦ clock (stripParameter s)))
    (u : ContinuationStrip D lower upper input output)
    (K : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) K)
    {a b : ℝ} (hab : a < b) :
    (∫ z in unitSquare, planeAreaDensity form.val (actualSewnWindow W clock u a b) z) =
      (∫ z in Icc a b ×ˢ T, stripSymplecticAreaDensity form (stripMap u.map) z) +
      ∫ z in Icc a b ×ˢ T, planeAreaDensity form.val
        (physicalCollar W.outgoingProfile W.incomingProfile clock u) z := by
  let B : Point → M := physicalCollar W.outgoingProfile W.incomingProfile clock u
  let L : Point → M := fun z ↦ B (a + (b - a) * z.1, χ z.2)
  let C : Point → M := fun z ↦ stripMap u.map (a + (b - a) * z.1, χ z.2)
  have hB : ContMDiff P I ∞ B := contMDiff_physicalCollar
    (contDiff_cylindricalTestProfile W.H (W.C + 1))
    (contDiff_cylindricalTestProfile W.H (-W.C - 2)) hclock u
  have hparam : ContMDiff P P ∞ (fun z : Point ↦ (a + (b - a) * z.1, χ z.2)) :=
    ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
      (Real.smoothTransition.contDiff.comp contDiff_snd)).contMDiff
  have hL : ContMDiff P I ∞ L := hB.comp hparam
  have hC : ContMDiff P I ∞ C :=
    contMDiffOn_univ.mp (u.smooth.comp hparam.contMDiffOn
      (fun z _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩))
  have hleft (z : Point) (hz : z.2 < (1 / 2 : ℝ)) :
      actualSewnWindow W clock u a b z = L (z.1, 2 * z.2) := by
    change endpointShearedPath W (clock (stripParameter (a + (b - a) * z.1)))
      (stripMap u.map (a + (b - a) * z.1, χ (2 * z.2 - 1))) (χ (2 * z.2)) =
        physicalCollar W.outgoingProfile W.incomingProfile clock u
          (a + (b - a) * z.1, χ (2 * z.2))
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 * z.2 - 1 ≤ 0)]
    have hlabel : u.map (stripParameter (a + (b - a) * z.1), chordStart) ∈
        cobordismFixedBoundaryLower
          (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile
            (clock (stripParameter (a + (b - a) * z.1)))) K := by
      rw [← hlower]
      exact u.atLower _
    have hgraph : (stripMap u.map (a + (b - a) * z.1, 0)).1.1 ∈
        range (cobordismFixedPlanarParam
          (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile
            (clock (stripParameter (a + (b - a) * z.1))))) := by
      simpa only [stripMap, chordParameter, projIcc_left] using hlabel.1
    rw [endpointShearedPath_eq_graphBand W _ _ _ hgraph]
    rfl
  have hright (z : Point) (hz : (1 / 2 : ℝ) < z.2) :
      actualSewnWindow W clock u a b z = C (z.1, 2 * z.2 - 1) := by
    simp [actualSewnWindow, actualSewnPhysicalMap, C, endpointShearedPath,
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * z.2)]
  have hstrip : ContMDiffOn P I ∞ (stripMap u.map) ((univ : Set ℝ) ×ˢ T) := by
    have heq : ((univ : Set ℝ) ×ˢ T) = Floer.closedStrip := by
      ext z
      simp only [mem_prod, mem_univ, true_and, Floer.closedStrip, mem_ofPred_eq]
    rw [heq]
    exact u.smooth
  have hLarea := integral_planeAreaDensity_affine_transition form hB hab
  have hCarea := integral_planeAreaDensity_affine_transition_on_strip form hstrip hab
  calc
    (∫ z in unitSquare, planeAreaDensity form.val (actualSewnWindow W clock u a b) z) =
        (∫ z in unitSquare, planeAreaDensity form.val L z) +
        (∫ z in unitSquare, planeAreaDensity form.val C z) :=
      integral_planeAreaDensity_half_sewing form
        (contMDiff_actualSewnWindow W hclock u a b) hL hC hleft hright
    _ = _ := by
      rw [hLarea, hCarea]
      exact add_comm _ _

/-- In the actual native product form, the correction is precisely the
previously constructed full collar area, with the same original lower
boundary and physical clock. -/
theorem integral_nativeArea_actualSewnWindow
    {nativeD : ContinuationData (nativeLiftedCollarForm.prod (sphereProductForm ι))}
    {clock : ChordInterval → ℝ}
    (hclock : ContDiff ℝ ∞ (fun s : ℝ ↦ clock (stripParameter s)))
    (u : ContinuationStrip nativeD lower upper input output)
    (K : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) K)
    {a b : ℝ} (hab : a < b) :
    (∫ z in unitSquare,
      planeAreaDensity (nativeLiftedCollarForm.prod (sphereProductForm ι)).val
        (actualSewnWindow W clock u a b) z) =
      (∫ z in Icc a b ×ˢ T,
        stripSymplecticAreaDensity (nativeLiftedCollarForm.prod (sphereProductForm ι))
          (stripMap u.map) z) +
      fullArea (sphereProductForm ι) W.outgoingProfile W.incomingProfile
        (fun s ↦ clock (stripParameter s)) (fun s ↦ stripMap u.map (s, 0)) a b := by
  rw [integral_planeAreaDensity_actualSewnWindow W hclock u K hlower hab]
  congr 1
  let B : Point → M := physicalCollar W.outgoingProfile W.incomingProfile clock u
  let ρ : Point → ℝ :=
    planeAreaDensity (nativeLiftedCollarForm.prod (sphereProductForm ι)).val B
  have hB : ContMDiff P I ∞ B := contMDiff_physicalCollar
    (contDiff_cylindricalTestProfile W.H (W.C + 1))
    (contDiff_cylindricalTestProfile W.H (-W.C - 2)) hclock u
  have hρ : Continuous ρ :=
    ((nativeLiftedCollarForm.prod (sphereProductForm ι)).isSmoothForm.of_le
      (by simp)).continuous_apply_mfderiv (hB.of_le (by simp)) (1, 0) (0, 1)
  have hi : IntegrableOn ρ (Icc a b ×ˢ T) :=
    hρ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hip : Integrable ρ ((volume.restrict (Icc a b)).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hi
  have hrect : (∫ z in Icc a b ×ˢ T, ρ z) =
      ∫ r in a..b, ∫ t in (0 : ℝ)..1, ρ (r, t) := by
    simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod,
      intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc] using integral_prod ρ hip
  have hphysical : NativeContinuationBoundaryCollar.physicalCollar
      W.outgoingProfile W.incomingProfile clock u =
      NativeContinuationBoundaryCollar.collar W.outgoingProfile W.incomingProfile
        (fun s ↦ clock (stripParameter s)) (fun s ↦ stripMap u.map (s, 0)) := by
    funext z
    rfl
  change (∫ z in Icc a b ×ˢ T, ρ z) = _
  rw [hrect]
  simp only [ρ, B, hphysical, NativeContinuationBoundaryCollar.fullArea,
    NativeContinuationBoundaryCollar.fullAreaDensity, planeAreaDensity,
    SmoothBundleForm.eval₂_apply]

end ActualWindow

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
