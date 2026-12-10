module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficients

/-!
# Native coefficients from a genuinely parameter-dependent finite readout

The parameter changes the physical tube as well as the continuation datum.
The vertical differential below varies only the state displacement.  The
horizontal differential varies the source feature, holding the parameter
fixed.  Both differentials are formed from the joint readout, so their
dependence on the original parameter remains inside the resulting smooth
coefficient functions.  No smoothness or native matching of those
coefficients is an input.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

open Floer Floer.V4 NativeInterface.V2 NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Point" => (ℝ × ℝ)
local notation "Jet(" X ")" => (X × (Point →L[ℝ] X))

variable {E A X P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The literal state differential of the joint physical readout. -/
def jointVertical (q : P × (X × E) → A) (p : P × (X × E)) : E →L[ℝ] A :=
  (fderiv ℝ q p).comp
    ((ContinuousLinearMap.inr ℝ P (X × E)).comp (ContinuousLinearMap.inr ℝ X E))

/-- The source differential holds both the parameter and displacement fixed. -/
def jointHorizontal (q : P × (X × E) → A)
    (p : P × (Jet(X) × E)) (v : Point) : A :=
  fderiv ℝ q (p.1, p.2.1.1, p.2.2) (0, p.2.1.2 v, 0)

/-- The domain uses the vertical derivative of this same physical readout. -/
def jointDomain (q : P × (X × E) → A) (O : Set A) : Set (P × (Jet(X) × E)) :=
  {p | Injective (jointVertical q (p.1, p.2.1.1, p.2.2)) ∧
    q (p.1, p.2.1.1, p.2.2) ∈ O}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] in
theorem vertical_atParameter (q : P × (X × E) → A)
    (hq : ContDiff ℝ ∞ q) (a : P) (y : X × E) :
    vertical (fun r : X × E ↦ q (a, r)) y = jointVertical q (a, y) := by
  have h := (hq.differentiable (by simp) (a, y)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right a y)
  have hf : fderiv ℝ (fun r : X × E ↦ q (a, r)) y =
      (fderiv ℝ q (a, y)).comp (ContinuousLinearMap.inr ℝ P (X × E)) := h.fderiv
  rw [vertical, hf]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] in
theorem horizontal_atParameter (q : P × (X × E) → A)
    (hq : ContDiff ℝ ∞ q) (a : P) (p : Jet(X) × E) (v : Point) :
    horizontal (fun r : X × E ↦ q (a, r)) p v = jointHorizontal q (a, p) v := by
  have h := (hq.differentiable (by simp) (a, (p.1.1, p.2))).hasFDerivAt.comp
    (p.1.1, p.2) (hasFDerivAt_prodMk_right a (p.1.1, p.2))
  have hf : fderiv ℝ (fun r : X × E ↦ q (a, r)) (p.1.1, p.2) =
      (fderiv ℝ q (a, p.1.1, p.2)).comp
        (ContinuousLinearMap.inr ℝ P (X × E)) := h.fderiv
  rw [horizontal, featureValue, hf]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] in
theorem mem_jointDomain_iff (q : P × (X × E) → A)
    (hq : ContDiff ℝ ∞ q) (O : Set A) (a : P) (p : Jet(X) × E) :
    (a, p) ∈ jointDomain q O ↔
      p ∈ domain (fun r : X × E ↦ q (a, r)) O := by
  change (Injective (jointVertical q (a, p.1.1, p.2)) ∧ q (a, p.1.1, p.2) ∈ O) ↔ _
  rw [← vertical_atParameter q hq]
  rfl

/-- Principal coefficient in the actual moving vertical frame. -/
def jointPrincipal (q : P × (X × E) → A) (clock : X → Point)
    (J : (P × Point) × A → A →L[ℝ] A)
    (p : P × (Jet(X) × E)) : E →L[ℝ] E :=
  let v := jointVertical q (p.1, p.2.1.1, p.2.2)
  let y := q (p.1, p.2.1.1, p.2.2)
  (cobordismFixedBoundary_smoothLeftInverse v).comp
    ((J ((p.1, clock p.2.1.1), y)).comp v)

/-- Zeroth coefficient includes both source derivatives of the moving tube. -/
def jointZeroth (q : P × (X × E) → A) (clock : X → Point)
    (J : (P × Point) × A → A →L[ℝ] A) (XH : (P × Point) × A → A)
    (p : P × (Jet(X) × E)) : E :=
  let v := jointVertical q (p.1, p.2.1.1, p.2.2)
  let y := q (p.1, p.2.1.1, p.2.2)
  cobordismFixedBoundary_smoothLeftInverse v
    (jointHorizontal q p (1, 0) +
      J ((p.1, clock p.2.1.1), y)
        (jointHorizontal q p (0, 1) - XH ((p.1, clock p.2.1.1), y)))

theorem jointPrincipal_atParameter (q : P × (X × E) → A)
    (hq : ContDiff ℝ ∞ q) (clock : X → Point)
    (J : (P × Point) × A → A →L[ℝ] A) (a : P) (p : Jet(X) × E) :
    jointPrincipal q clock J (a, p) =
      parameterPrincipal (fun r : X × E ↦ q (a, r)) clock J (a, p) := by
  simp only [jointPrincipal, parameterPrincipal, sourceAmbient, featureValue,
    vertical_atParameter q hq]

theorem jointZeroth_atParameter (q : P × (X × E) → A)
    (hq : ContDiff ℝ ∞ q) (clock : X → Point)
    (J : (P × Point) × A → A →L[ℝ] A) (XH : (P × Point) × A → A)
    (a : P) (p : Jet(X) × E) :
    jointZeroth q clock J XH (a, p) =
      parameterZeroth (fun r : X × E ↦ q (a, r)) clock J XH (a, p) := by
  simp only [jointZeroth, parameterZeroth, sourceAmbient, featureValue,
    vertical_atParameter q hq, horizontal_atParameter q hq]

/-- Joint smoothness follows from the actual readout and ambient fields. -/
theorem contDiffOn_jointCoefficients (q : P × (X × E) → A) (clock : X → Point)
    (hq : ContDiff ℝ ∞ q) (hc : ContDiff ℝ ∞ clock)
    {O : Set A} {J : (P × Point) × A → A →L[ℝ] A} {XH : (P × Point) × A → A}
    (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ O))
    (hX : ContDiffOn ℝ ∞ XH (univ ×ˢ O)) :
    ContDiffOn ℝ ∞ (jointPrincipal q clock J) (jointDomain q O) ∧
      ContDiffOn ℝ ∞ (jointZeroth q clock J XH) (jointDomain q O) := by
  let V := jointDomain q O
  let val (p : P × (Jet(X) × E)) : P × (X × E) := (p.1, p.2.1.1, p.2.2)
  have hv : ContDiff ℝ ∞ val :=
    contDiff_fst.prodMk (contDiff_snd.fst.fst.prodMk contDiff_snd.snd)
  have hD : ContDiff ℝ ∞ (fun p ↦ fderiv ℝ q (val p)) :=
    (contDiff_infty_iff_fderiv.1 hq).2.comp hv
  have hVrt : ContDiff ℝ ∞ (fun p ↦ jointVertical q (val p)) :=
    hD.clm_comp contDiff_const
  have hInv : ContDiffOn ℝ ∞ (fun p ↦
      cobordismFixedBoundary_smoothLeftInverse (jointVertical q (val p))) V :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hVrt.contDiffOn
      (fun _ hp ↦ hp.1)
  have hFull : ContDiff ℝ ∞ (fun p : P × (Jet(X) × E) ↦
      ((p.1, clock p.2.1.1), q (val p))) :=
    (contDiff_fst.prodMk (hc.comp contDiff_snd.fst.fst)).prodMk (hq.comp hv)
  have hJs : ContDiffOn ℝ ∞ (fun p : P × (Jet(X) × E) ↦
      J ((p.1, clock p.2.1.1), q (val p))) V :=
    hJ.comp hFull.contDiffOn (fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
  have hXs : ContDiffOn ℝ ∞ (fun p : P × (Jet(X) × E) ↦
      XH ((p.1, clock p.2.1.1), q (val p))) V :=
    hX.comp hFull.contDiffOn (fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
  have hHor (e : Point) : ContDiff ℝ ∞ (fun p : P × (Jet(X) × E) ↦
      jointHorizontal q p e) :=
    hD.clm_apply (contDiff_const.prodMk
      ((contDiff_snd.fst.snd.clm_apply contDiff_const).prodMk contDiff_const))
  exact ⟨hInv.clm_comp (hJs.clm_comp hVrt.contDiffOn),
    hInv.clm_apply ((hHor (1, 0)).contDiffOn.add
      (hJs.clm_apply ((hHor (0, 1)).contDiffOn.sub hXs)))⟩

section NativeMatch

variable {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Exact native matching uses the tube at the same original parameter. -/
theorem jointCoefficients_match_native
    (q : P × (X × E) → A) (clock : X → Point) (hq : ContDiff ℝ ∞ q)
    (S : P → SpatialStripTube I (M := M) δ planes)
    (i : M → A) (normalize : A → M) {O : Set A}
    (hO : IsOpen O) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize O)
    (hiO : MapsTo i univ O) (hleft : LeftInverse normalize i)
    (D : P → ContinuationData form) (χ : Point → X)
    (hχ : ContDiffOn ℝ ∞ χ Floer.closedStrip)
    (R : ℝ) (hc : ∀ z ∈ Floer.closedStrip,
      clock (χ z) = (continuationBoundedLength R z.1, z.2))
    (a : P)
    (hRead : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : E) (S a).radius,
      q (a, χ z, x) = i ((S a).tube (z, x)))
    (hCap : ∀ (z : Point) (x : M),
      (D a).hamiltonian ((continuationBoundedLength R z.1, z.2), x) =
          (D a).hamiltonian (z, x) ∧
      (D a).complexStructure.tangentEndomorphism ((continuationBoundedLength R z.1, z.2), x) =
          (D a).complexStructure.tangentEndomorphism (z, x))
    {z : Point} (hz : z ∈ openStrip) {x : E} (hx : x ∈ ball 0 (S a).radius)
    (hI : Injective (jointVertical q (a, χ z, x))) :
    let p := ((χ z, fderivWithin ℝ χ Floer.closedStrip z), x)
    jointPrincipal q clock (parameterAmbientStructure i normalize D) (a, p) =
        (S a).continuationPrincipalInFrame (D a) z x ∧
      jointZeroth q clock (parameterAmbientStructure i normalize D)
        (parameterAmbientHamiltonian i normalize D) (a, p) =
        (S a).continuationZerothResidualInFrame (D a) z x := by
  dsimp only
  rw [jointPrincipal_atParameter q hq, jointZeroth_atParameter q hq]
  exact parameterCoefficients_match_native (fun r : X × E ↦ q (a, r)) clock
    (S a) i normalize hO hi hN hiO hleft D χ hχ
    (hq.comp (contDiff_const.prodMk contDiff_id)) R hc hRead a hCap hz hx
    ((vertical_atParameter q hq a (χ z, x)).symm ▸ hI)

end NativeMatch
end JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients
