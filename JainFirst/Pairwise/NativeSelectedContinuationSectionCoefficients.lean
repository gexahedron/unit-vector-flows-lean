module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionCore
public import JainFirst.Pairwise.NativeSelectedContinuationSectionHamiltonian
public import JainFirst.Pairwise.CobordismFixedBoundaryGlobalReadout
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-! Exact principal and zeroth coefficients from the finite readout of one
physical continuation tube. The independent bounded clock is used only at
the coefficient evaluation; the horizontal derivative differentiates the
full displaced physical map at the literal source point. -/

@[expose] public noncomputable section

open Function Filter Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationSection

open Floer Floer.V4 NativeInterface.V2 Analysis Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters

private theorem stripClosed_mem_nhds {z : Point} (hz : z ∈ openStrip) : closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun w h ↦ show w.2 ∈ Icc (0 : ℝ) 1 from
      Ioo_subset_Icc_self (show w.2 ∈ Ioo (0 : ℝ) 1 from h))

variable {E A X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

local notation "FeatureArg(" X "," E ")" => ((X × (Point →L[ℝ] X)) × E)

variable (readout : X × E → A) (clock : X → Point)

/-- The literal operator in the displacement variable, before reading back
from the physical inclusion. -/
def vertical (q : (X × E)) : E →L[ℝ] A :=
  (fderiv ℝ readout q).comp (ContinuousLinearMap.inr ℝ X E)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [FiniteDimensional ℝ X] in
theorem contDiff_vertical (hr : ContDiff ℝ ∞ readout) :
    ContDiff ℝ ∞ (vertical readout) := by
  unfold vertical
  exact ((contDiff_infty_iff_fderiv.1 hr).2.clm_comp contDiff_const)

def featureValue (p : FeatureArg(X,E)) : (X × E) := (p.1.1, p.2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ X] in
private theorem contDiff_featureValue : ContDiff ℝ ∞ (featureValue (X := X) (E := E)) :=
  contDiff_fst.fst.prodMk contDiff_snd

def domain (O : Set A) : Set FeatureArg(X,E) :=
  {p | Injective (vertical readout (featureValue p)) ∧ readout (featureValue p) ∈ O}

omit [FiniteDimensional ℝ X] in
theorem isOpen_domain (hr : ContDiff ℝ ∞ readout) {O : Set A} (hO : IsOpen O) :
    IsOpen (domain readout O) :=
  ((isOpen_cobordismFixedBoundary_injectiveOperator (E := E) (W := A)).preimage
    ((contDiff_vertical readout hr).continuous.comp contDiff_featureValue.continuous)).inter
    (hO.preimage (hr.continuous.comp contDiff_featureValue.continuous))

def horizontal (p : FeatureArg(X,E)) (v : Point) : A :=
  fderiv ℝ readout (featureValue p) (p.1.2 v, 0)

def sourceAmbient (p : FeatureArg(X,E)) : Point × A := (clock p.1.1, readout (featureValue p))

/-- The state principal of the actual continuation datum, in the same frame
as the original tube. -/
def principal (J : Point × A → A →L[ℝ] A) (p : Λ × FeatureArg(X,E)) : E →L[ℝ] E :=
  let v := vertical readout (featureValue p.2)
  (cobordismFixedBoundary_smoothLeftInverse v).comp ((J (sourceAmbient readout clock p.2)).comp v)

/-- Exact coefficients include both genuine source derivatives and the original
two-variable Hamiltonian vector field at the displaced physical point. -/
def zeroth (J : Point × A → A →L[ℝ] A) (XH : (Λ × Point) × A → A) (p : Λ × FeatureArg(X,E)) : E :=
  let v := vertical readout (featureValue p.2)
  let d := sourceAmbient readout clock p.2
  cobordismFixedBoundary_smoothLeftInverse v
    (horizontal readout p.2 (1, 0) +
      J d (horizontal readout p.2 (0, 1) - XH ((p.1, d.1), d.2)))

omit [FiniteDimensional ℝ X] in
theorem contDiffOn_coefficients
    (hr : ContDiff ℝ ∞ readout) (hc : ContDiff ℝ ∞ clock)
    {O : Set A} {J : Point × A → A →L[ℝ] A} {XH : (Λ × Point) × A → A}
    (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ O)) (hX : ContDiffOn ℝ ∞ XH (univ ×ˢ O)) :
    ContDiffOn ℝ ∞ (principal readout clock J) (univ ×ˢ domain readout O) ∧
      ContDiffOn ℝ ∞ (zeroth readout clock J XH) (univ ×ˢ domain readout O) := by
  let D : Set (Λ × FeatureArg(X,E)) := univ ×ˢ domain readout O
  let val (p : Λ × FeatureArg(X,E)) := featureValue p.2
  have hv : ContDiff ℝ ∞ val := contDiff_featureValue.comp contDiff_snd
  have hv' : ContDiff ℝ ∞ (fun p ↦ vertical readout (val p)) :=
    (contDiff_vertical readout hr).comp hv
  have hrd : ContDiffOn ℝ ∞ (fun p ↦ cobordismFixedBoundary_smoothLeftInverse
      (vertical readout (val p))) D :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hv'.contDiffOn
      (fun _ hp ↦ hp.2.1)
  have hsrc : ContDiff ℝ ∞ (fun p : Λ × FeatureArg(X,E) ↦ sourceAmbient readout clock p.2) :=
    (hc.comp contDiff_snd.fst.fst).prodMk (hr.comp hv)
  have hs : ContDiffOn ℝ ∞ (fun p : Λ × FeatureArg(X,E) ↦ J (sourceAmbient readout clock p.2)) D :=
    hJ.comp hsrc.contDiffOn (fun _ hp ↦ ⟨mem_univ _, hp.2.2⟩)
  have hX' : ContDiffOn ℝ ∞ (fun p : Λ × FeatureArg(X,E) ↦
      XH ((p.1, (sourceAmbient readout clock p.2).1), (sourceAmbient readout clock p.2).2)) D :=
    hX.comp ((contDiff_fst.prodMk hsrc.fst).prodMk hsrc.snd).contDiffOn
      (fun _ hp ↦ ⟨mem_univ _, hp.2.2⟩)
  have hHor (e : Point) : ContDiff ℝ ∞ (fun p : Λ × FeatureArg(X,E) ↦ horizontal readout p.2 e) :=
    (((contDiff_infty_iff_fderiv.1 hr).2.comp hv)).clm_apply
      ((contDiff_snd.fst.snd.clm_apply contDiff_const).prodMk contDiff_const)
  exact ⟨hrd.clm_comp (hs.clm_comp hv'.contDiffOn),
    hrd.clm_apply ((hHor (1, 0)).contDiffOn.add
      (hs.clm_apply ((hHor (0, 1)).contDiffOn.sub hX')))⟩

section ActualTube

variable {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (S : SpatialStripTube I (M := M) δ planes)
  (i : M → A) (normalize : A → M) {U : Set A}
  (hU : IsOpen U) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
  (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U)
  (hiU : MapsTo i univ U) (hleft : LeftInverse normalize i)
  (F : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
  (χ : Point → X) (hχ : ContDiffOn ℝ ∞ χ closedStrip)
  (hr : ContDiff ℝ ∞ readout)
  (hc : ∀ z ∈ closedStrip, clock (χ z) = (continuationBoundedLength 1 z.1, z.2))
  (hRead : ∀ z ∈ closedStrip, ∀ x ∈ ball (0 : E) S.radius,
    readout (χ z, x) = i (S.tube (z, x)))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem held_fixed_mdifferentiable
    {z : Point} (hz : z ∈ openStrip) {x : E} (hx : x ∈ ball 0 S.radius) :
    MDifferentiableAt 𝓘(ℝ, Point) I (fun q ↦ S.tube (q, x)) z := by
  have h := S.tube_smooth.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
    (fun _ hq ↦ ⟨hq, hx⟩)
  exact ((h z (Ioo_subset_Icc_self hz)).contMDiffAt
    (stripClosed_mem_nhds hz)).mdifferentiableAt (by simp)

include hr hi hRead in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [FiniteDimensional ℝ X] [IsManifold I ∞ M] in
private theorem vertical_matches_frame {z : Point} (hz : z ∈ closedStrip)
    {x : E} (hx : x ∈ ball 0 S.radius) (v : E) :
    vertical readout (χ z, x) v =
      mfderiv I 𝓘(ℝ, A) i (S.tube (z, x)) ((S.tube_frame z x hx).symm v) := by
  let tube (y : E) := S.tube (z, y)
  have hTube : ContMDiffOn 𝓘(ℝ, E) I ∞ tube (ball 0 S.radius) :=
    S.tube_smooth.comp ((contDiff_const (c := z)).prodMk contDiff_id).contMDiff.contMDiffOn
      (fun _ hy ↦ ⟨hz, hy⟩)
  have hmd := ((hTube x hx).contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)
  have hI := hi.mdifferentiableAt (by simp) (x := tube x)
  have he : (fun y ↦ readout (χ z, y)) =ᶠ[𝓝 x] i ∘ tube := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact hRead z hz y hy
  have hF := ((hr.differentiable (by simp) (χ z, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (χ z) x)).congr_of_eventuallyEq he.symm
  have hD := mfderiv_comp x hI hmd
  rw [mfderiv_eq_fderiv] at hD
  have heq : vertical readout (χ z, x) = (mfderiv I 𝓘(ℝ, A) i (tube x)).comp
      (mfderiv 𝓘(ℝ, E) I tube x) := hF.fderiv.symm.trans hD
  calc
    _ = (mfderiv I 𝓘(ℝ, A) i (tube x)) (mfderiv 𝓘(ℝ, E) I tube x v) :=
      DFunLike.congr_fun heq v
    _ = _ := congrArg (mfderiv I 𝓘(ℝ, A) i (tube x)) (S.tube_frame_symm z x hx v).symm

include hr hi hχ hRead in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [FiniteDimensional ℝ X] [IsManifold I ∞ M] in
private theorem horizontal_matches_frame {z : Point} (hz : z ∈ openStrip)
    {x : E} (hx : x ∈ ball 0 S.radius) (e : Point) :
    horizontal readout ((χ z, fderivWithin ℝ χ closedStrip z), x) e =
      mfderiv I 𝓘(ℝ, A) i (S.tube (z, x))
        (mfderiv 𝓘(ℝ, Point) I (fun q ↦ S.tube (q, x)) z e) := by
  let tube (q : Point) := S.tube (q, x)
  have hzC := Ioo_subset_Icc_self hz
  have hn := stripClosed_mem_nhds hz
  have ht := held_fixed_mdifferentiable S hz hx
  have hi' := hi.mdifferentiableAt (by simp) (x := tube z)
  have hχ' := ((hχ z hzC).contDiffAt hn).differentiableAt (by simp)
  have he : (fun q ↦ readout (χ q, x)) =ᶠ[𝓝 z] i ∘ tube := by
    filter_upwards [hn] with q hq
    exact hRead q hq x hx
  have hF := ((hr.differentiable (by simp) (χ z, x)).hasFDerivAt.comp z
    (hχ'.hasFDerivAt.prodMk (hasFDerivAt_const x z))).congr_of_eventuallyEq he.symm
  have hD := mfderiv_comp z hi' ht
  rw [mfderiv_eq_fderiv] at hD
  have hEq := DFunLike.congr_fun (hF.fderiv.symm.trans hD) e
  change fderiv ℝ readout (χ z, x) (fderivWithin ℝ χ closedStrip z e, 0) = _
  rwa [fderivWithin_of_mem_nhds hn]

include hr hi hRead in
omit [FiniteDimensional ℝ X] [IsManifold I ∞ M] in
private theorem inverse_matches_frame {z : Point} (hz : z ∈ closedStrip)
    {x : E} (hx : x ∈ ball 0 S.radius) (hI : Injective (vertical readout (χ z, x)))
    (v : TangentSpace I (S.tube (z, x))) :
    cobordismFixedBoundary_smoothLeftInverse (vertical readout (χ z, x))
      (mfderiv I 𝓘(ℝ, A) i (S.tube (z, x)) v : A) = S.tube_frame z x hx v := by
  let e := S.tube_frame z x hx
  have h := vertical_matches_frame readout S i hi χ hr hRead hz hx (e v)
  change vertical readout (χ z, x) (e v) = mfderiv I 𝓘(ℝ, A) i (S.tube (z, x)) (e.symm (e v)) at h
  rw [e.symm_apply_apply] at h
  rw [← h]
  exact cobordismFixedBoundary_smoothLeftInverse_left _ hI _

omit [FiniteDimensional ℝ E] in
private theorem retained_coefficients_at_boundedLength (a : Λ) (z : Point) (x : M) :
    (F.data a).hamiltonian ((continuationBoundedLength 1 z.1, z.2), x) =
        (F.data a).hamiltonian (z, x) ∧
      (F.data a).complexStructure.tangentEndomorphism ((continuationBoundedLength 1 z.1, z.2), x) =
        (F.data a).complexStructure.tangentEndomorphism (z, x) := by
  have hp := F.exact_negative a
  exact (F.data a).coefficients_at_boundedLength (by norm_num : (0 : ℝ) ≤ 1)
    ⟨fun s hs ↦ hp.hamiltonian s (show s ≤ 0 from (show s ≤ -(1 : ℝ) from hs).trans (by norm_num)),
      fun s hs ↦ hp.complexStructure s (show s ≤ 0 from (show s ≤ -(1 : ℝ) from hs).trans (by norm_num))⟩
    (F.exact_positive a) z x

include hU hi hN hiU hleft hχ hr hc hRead in
omit [FiniteDimensional ℝ X] in
/-- Both finite coefficient functions are the actual operators of the same
tube, not a pulled-back ordinary or approximate equation. -/
theorem coefficients_match_native
    (a : Λ) {z : Point} (hz : z ∈ openStrip) {x : E}
    (hx : x ∈ ball 0 S.radius) (hI : Injective (vertical readout (χ z, x))) :
    let p : FeatureArg(X,E) := ((χ z, fderivWithin ℝ χ closedStrip z), x)
    let J := continuationSpatialAmbientStructure i normalize D₀.complexStructure
    let V := selectedContinuationAmbientHamiltonian i normalize F
    principal readout clock J (a, p) = S.continuationPrincipalInFrame (F.data a) z x ∧
      zeroth readout clock J V (a, p) = S.continuationZerothResidualInFrame (F.data a) z x := by
  dsimp only
  let y := S.tube (z, x)
  let e := S.tube_frame z x hx
  let di : E →L[ℝ] A := mfderiv I 𝓘(ℝ, A) i y
  let z' : Point := (continuationBoundedLength 1 z.1, z.2)
  let J := (F.data a).complexStructure.tangentEndomorphism (z, y)
  let V := form.hamiltonianVectorField (fun q ↦ (F.data a).hamiltonian (z, q)) y
  let q : FeatureArg(X,E) := ((χ z, fderivWithin ℝ χ closedStrip z), x)
  let ag := continuationSpatialAmbientStructure i normalize D₀.complexStructure
  let af := selectedContinuationAmbientHamiltonian i normalize F
  have hzC := Ioo_subset_Icc_self hz
  have hsrc : sourceAmbient readout clock q = (z', i y) := by
    change (clock (χ z), readout (χ z, x)) = _
    rw [hc z hzC, hRead z hzC x hx]
  have hJ (v : TangentSpace I y) : ag (z', i y) (di v) = di (J v) := by
    calc
      _ = di (D₀.complexStructure.tangentEndomorphism (z', y) v) :=
        continuationSpatialAmbientStructure_apply_inclusion i normalize D₀.complexStructure
          hU hi hN hiU hleft z' y v
      _ = di ((F.data a).complexStructure.tangentEndomorphism (z', y) v) :=
        congrArg (fun Q ↦ di (Q.tangentEndomorphism (z', y) v)) (F.sameComplexStructure a).symm
      _ = _ := congrArg di
        (DFunLike.congr_fun (retained_coefficients_at_boundedLength F a z y).2 v)
  have hV : af ((a, z'), i y) = di V := by
    have h : (fun p ↦ (F.data a).hamiltonian (z', p)) =
        fun p ↦ (F.data a).hamiltonian (z, p) :=
      funext fun p ↦ (retained_coefficients_at_boundedLength F a z p).1
    calc
      _ = di (form.hamiltonianVectorField (fun p ↦ (F.data a).hamiltonian (z', p)) y) :=
        selectedContinuationAmbientHamiltonian_apply_inclusion i normalize F hleft a z' y
      _ = _ := congrArg (fun k : M → ℝ ↦ di (form.hamiltonianVectorField k y)) h
  have hVrt (v : E) : vertical readout (χ z, x) v = di (e.symm v) :=
    vertical_matches_frame readout S i hi χ hr hRead hzC hx v
  have hInv (v : TangentSpace I y) :
      cobordismFixedBoundary_smoothLeftInverse (vertical readout (χ z, x)) (di v) = e v :=
    inverse_matches_frame readout S i hi χ hr hRead hzC hx hI v
  have hH (v : Point) : horizontal readout q v = di (mfderiv 𝓘(ℝ, Point) I (fun w ↦ S.tube (w, x)) z v) :=
    horizontal_matches_frame readout S i hi χ hχ hr hRead hz hx v
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    simp only [SpatialStripTube.continuationPrincipalInFrame, dite_eq_left hx]
    change cobordismFixedBoundary_smoothLeftInverse (vertical readout (χ z, x))
      (ag (sourceAmbient readout clock q) (vertical readout (χ z, x) v)) = e (J (e.symm v))
    rw [hsrc, hVrt, hJ, hInv]
  · simp only [SpatialStripTube.continuationZerothResidualInFrame, dite_eq_left hx]
    let dₛ := mfderiv 𝓘(ℝ, Point) I (fun w ↦ S.tube (w, x)) z (1, 0)
    let dₜ := mfderiv 𝓘(ℝ, Point) I (fun w ↦ S.tube (w, x)) z (0, 1)
    change cobordismFixedBoundary_smoothLeftInverse (vertical readout (χ z, x))
      (horizontal readout q (1, 0) + ag (sourceAmbient readout clock q)
        (horizontal readout q (0, 1) -
          af ((a, (sourceAmbient readout clock q).1), (sourceAmbient readout clock q).2))) =
      e (dₛ + J (dₜ - V))
    rw [hsrc, hH, hH, hV, ← map_sub, hJ, ← map_add, hInv]

end ActualTube
end JainFirst.Pairwise.NativeSelectedContinuationSection

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationSection.coefficients_match_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedContinuationSection.coefficients_match_native
