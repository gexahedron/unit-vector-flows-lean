module

public import JainFirst.Analysis.LocalAutonomousJetSection
import all JainFirst.Analysis.LocalAutonomousJetSection
public import JainFirst.Native.BlockF2FibreTransport
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Nonlinear equations on the literal completed strip carrier

The value reader supplies actual continuous coordinates. The derivatives are
read from the second and third slots of the fixed growing-weight jet completion.
The local section is smooth and its derivative at zero is the actual constant
principal operator used in the native inverse theorem.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal BoundedContinuousFunction

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (δ : ℝ) (P : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "ν" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "W" => StripW1p δ P p

/-- The actual already-weighted longitudinal derivative slot. -/
def stripRawDs : W →L[ℝ] StripLp (E := V) p :=
  (((ContinuousLinearMap.fst ℝ V V).comp
    (ContinuousLinearMap.snd ℝ V (V × V))).compLpL p ν).comp (StripW1p δ P p).subtypeL

/-- The actual already-weighted transverse derivative slot. -/
def stripRawDt : W →L[ℝ] StripLp (E := V) p :=
  (((ContinuousLinearMap.snd ℝ V V).comp
    (ContinuousLinearMap.snd ℝ V (V × V))).compLpL p ν).comp (StripW1p δ P p).subtypeL

theorem stripRawDs_ae (x : W) : stripRawDs δ P p x =ᵐ[ν] fun z ↦ (x.val z).2.1 :=
  ((ContinuousLinearMap.fst ℝ V V).comp
    (ContinuousLinearMap.snd ℝ V (V × V))).coeFn_compLpL x.val

theorem stripRawDt_ae (x : W) : stripRawDt δ P p x =ᵐ[ν] fun z ↦ (x.val z).2.2 :=
  ((ContinuousLinearMap.snd ℝ V V).comp
    (ContinuousLinearMap.snd ℝ V (V × V))).coeFn_compLpL x.val

/-- The principal operator is exactly the sum of the two bounded raw readers. -/
theorem stripConstantPrincipal_eq_raw (J : V →L[ℝ] V) :
    stripConstantPrincipal J δ P p =
      stripRawDs δ P p + (J.compLpL p ν).comp (stripRawDt δ P p) := by
  ext1 x
  apply Lp.ext
  filter_upwards [stripConstantPrincipal_ae J δ P p x,
    stripRawDs_ae δ P p x, stripRawDt_ae δ P p x,
    J.coeFn_compLpL (stripRawDt δ P p x),
    Lp.coeFn_add (stripRawDs δ P p x) ((J.compLpL p ν) (stripRawDt δ P p x))]
    with z hprincipal hds hdt hJ hsum
  change stripConstantPrincipal J δ P p x z =
    (stripRawDs δ P p x + (J.compLpL p ν) (stripRawDt δ P p x)) z
  rw [hprincipal, hsum, Pi.add_apply, hJ, hds, hdt]

variable [ProperSpace V]
variable (R : (StripW1p δ P p) →L[ℝ] BoundedContinuousFunction (ℝ × ℝ) V)
variable (G : V → V →L[ℝ] V) (r : ℝ) (hG : ContinuousOn G (ball 0 r))

/-- A local nonlinear CR section on the original native weighted completion. -/
def stripNonlinearSection : W → StripLp (E := V) p :=
  localAutonomousJetSection R (stripRawDs δ P p) (stripRawDt δ P p) G r hG

theorem stripNonlinearSection_ae (x : W) (hx : ‖R x‖ < r) :
    stripNonlinearSection δ P p R G r hG x =ᵐ[ν]
      fun z ↦ (x.val z).2.1 + G (R x z) (x.val z).2.2 := by
  filter_upwards [localAutonomousJetSection_ae R (stripRawDs δ P p) (stripRawDt δ P p)
    G r hG x hx, stripRawDs_ae δ P p x, stripRawDt_ae δ P p x] with z h hds hdt
  exact h.trans (by rw [hds, hdt])

@[simp]
theorem stripNonlinearSection_zero : stripNonlinearSection δ P p R G r hG 0 = 0 :=
  localAutonomousJetSection_zero R (stripRawDs δ P p) (stripRawDt δ P p) G r hG

/-- On every represented smooth section, this is the weight times its actual
coordinate CR expression. -/
theorem stripNonlinearSection_smoothCore (ξ : ℝ × ℝ → V) (x : W)
    (hx : ‖R x‖ < r) (hR : ∀ z ∈ Floer.closedStrip, R x z = ξ z)
    (hjet : (x.val : ℝ × ℝ → V × V × V) =ᵐ[ν] stripJet δ ξ) :
    stripNonlinearSection δ P p R G r hG x =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) •
        (fderivWithin ℝ ξ Floer.closedStrip z (1, 0) +
          G (ξ z) (fderivWithin ℝ ξ Floer.closedStrip z (0, 1))) := by
  have hopen : MeasurableSet Floer.openStrip :=
    (isOpen_Ioo.preimage continuous_snd).measurableSet
  filter_upwards [stripNonlinearSection_ae δ P p R G r hG x hx, hjet,
    ae_restrict_mem hopen] with z hz hraw hmem
  have hclosed : z ∈ Floer.closedStrip := ⟨hmem.1.le, hmem.2.le⟩
  rw [hz, hraw, hR z hclosed]
  simp [stripJet, smul_add]

variable {G r}

/-- All orders of smoothness in the genuine completed source norm. -/
theorem contDiffOn_stripNonlinearSection (hG : ContDiffOn ℝ ∞ G (ball 0 r)) :
    ContDiffOn ℝ ∞ (stripNonlinearSection δ P p R G r hG.continuousOn)
      (R ⁻¹' ball 0 r) :=
  contDiffOn_localAutonomousJetSection R (stripRawDs δ P p) (stripRawDt δ P p) hG

/-- The derivative is the existing native principal operator, with no substitute
operator or derivative assumption. -/
theorem hasFDerivAt_stripNonlinearSection_zero
    (hr : 0 < r) (hG : ContDiffOn ℝ ∞ G (ball 0 r)) :
    HasFDerivAt (stripNonlinearSection δ P p R G r hG.continuousOn)
      (stripConstantPrincipal (G 0) δ P p) 0 := by
  rw [stripConstantPrincipal_eq_raw]
  exact hasFDerivAt_localAutonomousJetSection_zero R
    (stripRawDs δ P p) (stripRawDt δ P p) hr hG

end JainFirst.Native.Slice.Block
