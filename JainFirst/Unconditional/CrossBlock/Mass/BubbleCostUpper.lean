module

public import JainFirst.Unconditional.CrossBlock.Mass.AreaPositivity
public import JainFirst.J0SplitDiscs
public import JainFirst.Pairwise.NativeCylindricalTraceMonotonicity
public import JainFirst.Pairwise.CobordismFixedBoundaryCarriers
public import JainFirst.Floer.SphereProduct
import all JainFirst.J0SplitDiscs

/-!
# The disc cost on the literal upper label

Action `cross-block-bubbles--profile-bubble-mass`, bubble cost, upper label. On the literal product the upper label
is `cylindricalTrace hR ×ˢ range Q`. A smooth disc on it splits into its trace factor and its remaining factor, and
its area is the sum of the two factor areas (`Disc.area_prod`). The trace factor has area `π` times its geometric
Maslov character, which is even (`trace-maslov`, proved). The remaining factor is assumed to have disc areas in
`2πℤ` through an integer character (`FactorEvenPeriods`: area `π` times an even integer character on relative
classes). This is weaker than monotonicity: the character need not be the Maslov class. For a compact graph stage it
follows from the proved compact-stage class area (`area = 2π Σ deg`, character `2 Σ deg`); for the literal factors
`range P`, `range Q` it still needs their attachment to the stages and the comparison of smooth disc area with the
relative area of the class. The Maslov calibrations are not needed for it.
Hence every smooth disc on the upper label has area in `2πℤ`, and a nonconstant disc holomorphic for a tame
structure has area at least `2π`. The bubble cost itself is not assumed.
-/

@[expose] public noncomputable section

open CategoryTheory Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CrossBlock

open Floer JainFirst.Pairwise JainFirst.Pairwise.GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- **Even area periods of a factor brane**: an integer character on its integral relative classes, with even
values, such that the area of every smooth disc on the brane is `π` times the character of its class. It says that
the disc areas lie in `2πℤ` additively in the class; the character is not required to be the Maslov class. -/
def FactorEvenPeriods {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    (I : ModelWithCorners ℝ F H) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    (form : SmoothTwoForm I N) (L : Set N) : Prop :=
  ∃ μ : DiscClass (M := N) L →+ ℤ, (∀ b, Even (μ b)) ∧
    ∀ v : Disc I L, v.area form = Real.pi * (μ v.relClass : ℝ)

/-- A factor brane with even area periods has all disc areas in `2πℤ`. -/
theorem FactorEvenPeriods.exists_area_eq {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] {form : SmoothTwoForm I N} {L : Set N} (h : FactorEvenPeriods I form L)
    (v : Disc I L) : ∃ k : ℤ, v.area form = 2 * Real.pi * (k : ℝ) := by
  obtain ⟨μ, hμ, harea⟩ := h
  obtain ⟨k, hk⟩ := hμ v.relClass
  refine ⟨k, ?_⟩
  rw [harea, hk]
  push_cast
  ring

/-- Positive area in `2πℤ` is at least `2π`. -/
theorem two_pi_le_of_pos_of_eq_two_pi_mul {a : ℝ} (hpos : 0 < a) (k : ℤ)
    (hk : a = 2 * Real.pi * (k : ℝ)) : 2 * Real.pi ≤ a := by
  have hπ := Real.pi_pos
  have hkpos : (0 : ℝ) < k := by
    by_contra hle
    have : 2 * Real.pi * (k : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hle)
    linarith
  have hk1 : (1 : ℝ) ≤ k := by
    have : (0 : ℤ) < k := by exact_mod_cast hkpos
    exact_mod_cast this
  rw [hk]
  nlinarith

variable (D : Type) [Fintype D]
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))

/-- **Every smooth disc on the literal upper label has area in `2πℤ`.** -/
theorem upperLabelDisc_exists_area_eq {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    {Q : Set (D → UnitSphere)} (hQ : FactorEvenPeriods (sphereProductModel D) (sphereProductForm D) Q)
    (d : Disc (Iₘ D) (cylindricalTrace hR ×ˢ Q)) :
    ∃ k : ℤ, d.area (nativeForm D) = 2 * Real.pi * (k : ℝ) := by
  have hsplit : d.area (nativeForm D) =
      d.fst.area nativeLiftedCollarForm + d.snd.area (sphereProductForm D) :=
    Disc.area_prod d.fst d.snd nativeLiftedCollarForm (sphereProductForm D)
  obtain ⟨a, ha⟩ := cylindricalTraceRelativeMaslov_even hR hsmall d.fst.relClass
  obtain ⟨b, hb⟩ := hQ.exists_area_eq d.snd
  refine ⟨a + b, ?_⟩
  rw [hsplit, cylindricalTraceDisc_area_eq_pi_mul_maslov hR hsmall d.fst, ha, hb]
  push_cast
  ring

/-- **The disc cost on the literal upper label.** For every structure tamed by the native product form, every
nonconstant holomorphic disc with boundary on `cylindricalTrace hR ×ˢ Q` has area at least `2π`. -/
theorem upperLabel_two_pi_le_disc_area {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    {Q : Set (D → UnitSphere)} (hQ : FactorEvenPeriods (sphereProductModel D) (sphereProductForm D) Q)
    {J : SmoothAlmostComplexStructure (Iₘ D) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (hJ : (nativeForm D).Tames J) (d : HolomorphicDisc (Iₘ D) (cylindricalTrace hR ×ˢ Q) J)
    (hnc : d.val.Nonconstant) : 2 * Real.pi ≤ d.val.area (nativeForm D) := by
  obtain ⟨k, hk⟩ := upperLabelDisc_exists_area_eq D hR hsmall hQ d.val
  exact two_pi_le_of_pos_of_eq_two_pi_mul (holomorphicDisc_area_pos d hJ hnc) k hk

end JainFirst.Unconditional.CrossBlock
