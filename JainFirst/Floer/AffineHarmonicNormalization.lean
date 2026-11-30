module

public import JainFirst.Floer.AffineHarmonicMarkedReadback
public import JainFirst.Floer.AffineHarmonicRadiusMonotonicity
import all JainFirst.NativeInterface.V2.AffineNormalizedPathEmbed
import all JainFirst.NativeInterface.V2.AffineNormalizedMarkCoordinates
import all JainFirst.NativeInterface.V2.AffineParentFrame
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.AffineAnchoredEndCharts

/-! Exact covariance of the full harmonic end charts under marked normalization. -/

open Complex Filter Function Metric Set TauCeti
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer Floer.CayleyEnds

set_option backward.isDefEq.respectTransparency false

local notation "cayley" => fun w : ℂ ↦ (w - I) / (w + I)

variable {n : ℕ} (d : Domain n) (hn : 2 ≤ n)

local notation "W" => inputWidth d (Nat.le_trans (Nat.le_succ 1) hn)
local notation "x₀" => finiteCoordinate d (Fin.mk 0 (lt_of_lt_of_le (Nat.zero_lt_succ 1) hn))
local notation "D" => Subtype.val (stableNormalizedDomain hn d)

/-- The genuine affine change used by the three-anchor stable normalization. -/
def stableNormalizationAffine : BoundaryAffine :=
  let c := triangleCayleyCoordinate normalizedTriangle 1
  let a := (triangleCayleyCoordinate normalizedTriangle 2 - c) / W
  ⟨a, div_pos (sub_pos.mpr (triangleCayleyCoordinate_lt normalizedTriangle))
      (DomainTree.inputWidth_pos_of_stable d hn _), c - a * x₀⟩

theorem stableNormalizationAffine_finiteCoordinate (i : Fin n) :
    finiteCoordinate D i = (stableNormalizationAffine d hn).scale * finiteCoordinate d i +
      (stableNormalizationAffine d hn).offset := by
  rw [stableNormalizedDomain_finiteCoordinate]
  unfold stableNormalizationAffine
  dsimp only
  ring

/-- The actual normalizer acts by its affine upper-half-plane map in the two output frames. -/
theorem stableNormalizer_framedCayley {w : ℂ} (hw : 0 ≤ w.im) :
    (outputFrame D).toFun ((stableNormalizer hn d).toFun ((outputFrame d).invFun (cayley w))) =
      cayley (((stableNormalizationAffine d hn).scale : ℂ) * w + ((stableNormalizationAffine d hn).offset : ℂ)) := by
  let z := (outputFrame d).invFun (cayley w)
  have hDisc : cayley w ∈ closedDisc := (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hw).1
  have hNe : cayley w ≠ 1 := (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hw).2
  have hz : (outputFrame d).toFun z = cayley w := (outputFrame d).inverse.2 hDisc
  have hZd : (outputFrame d).toFun z ∈ closedDisc := by rwa [hz]
  have hZ₁ : (outputFrame d).toFun z ≠ 1 := by rwa [hz]
  have hW : outputHalfPlaneCoordinate d z = w := by
    unfold outputHalfPlaneCoordinate
    rw [hz]
    exact inverseCayley_cayley hw
  have hN : (D).puncture 0 = 1 := by
    unfold PolygonDomain.puncture
    rw [(stableNormalizedDomain hn d).property.1,ofReal_zero,zero_mul,exp_zero]
  change (outputFrame D).toFun ((stableNormalizer hn d).toFun z) = _
  rw [DomainTree.outputFrame_toFun_eq,hN,inv_one,one_mul,
    stableNormalizer_eq_normalizeUpperCoordinate_of_framed _ d hZd hZ₁, hW]
  congr 1
  unfold normalizeUpperCoordinate stableNormalizationAffine
  dsimp only
  push_cast
  ring

/-- Normalization scales the entire displacement vector from each finite mark. -/
theorem stableNormalizer_markedDisplacement_vector (i : Fin n) {z : ℂ} (hz : z ∈ d.surface) :
    outputHalfPlaneCoordinate D ((stableNormalizer hn d).toFun z) - (finiteCoordinate D i : ℂ) =
      ((stableNormalizationAffine d hn).scale : ℂ) * (outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)) := by
  let F := stableNormalizationAffine d hn
  let w := outputHalfPlaneCoordinate d z
  have hw : 0 ≤ w.im := outputHalfPlaneCoordinate_im_nonneg d hz
  have hz' : (outputFrame d).invFun (cayley w) = z := by
    have h : cayley w = (outputFrame d).toFun z := cayley_inverseCayley (DomainTree.outputFrame_on_surface hz).2
    rw [h,(outputFrame d).inverse.1 hz.1]
  have hA := stableNormalizer_framedCayley d hn hw
  rw [hz'] at hA
  have hW : outputHalfPlaneCoordinate D ((stableNormalizer hn d).toFun z) =
      (F.scale : ℂ) * w + (F.offset : ℂ) := by
    unfold outputHalfPlaneCoordinate
    rw [hA]
    exact inverseCayley_cayley (DomainTree.upperAffine_im_nonneg F.scale_pos.le hw)
  have he := stableNormalizationAffine_finiteCoordinate d hn i
  change finiteCoordinate D i = F.scale * finiteCoordinate d i + F.offset at he
  rw [hW,he]
  push_cast
  dsimp only [w]
  ring

/-- Normalization scales the distance from every finite mark in the affine frame. -/
theorem stableNormalizer_markedDisplacement (i : Fin n) {z : ℂ} (hz : z ∈ d.surface) :
    ‖outputHalfPlaneCoordinate D ((stableNormalizer hn d).toFun z) - (finiteCoordinate D i : ℂ)‖ =
      (stableNormalizationAffine d hn).scale * ‖outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)‖ := by
  rw [stableNormalizer_markedDisplacement_vector d hn i hz,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (stableNormalizationAffine d hn).scale_pos]

/-- The normalizer identifies the complete selected input cap in both directions. -/
theorem stableNormalizer_harmonicInputCap_iff (i : Fin n) {z : ℂ} (hz : z ∈ d.surface) :
    ‖outputHalfPlaneCoordinate D ((stableNormalizer hn d).toFun z) - (finiteCoordinate D i : ℂ)‖ ≤
      (harmonicAffineEndRadii D hn).input i ↔
      ‖outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)‖ ≤ (harmonicAffineEndRadii d hn).input i := by
  rw [stableNormalizer_markedDisplacement d hn i hz,
    show (harmonicAffineEndRadii D hn).input i = _ from
      harmonicAffineEndRadii_input_of_affine_equiv d D hn hn (Equiv.refl _)
        (stableNormalizationAffine d hn).scale_pos (stableNormalizationAffine_finiteCoordinate d hn) i]
  exact mul_le_mul_iff_right₀ (stableNormalizationAffine d hn).scale_pos

/-- The normalizer identifies the entire enclosing output exterior in both directions. -/
theorem stableNormalizer_harmonicOutputExterior_iff {z : ℂ} (hz : z ∈ d.surface) :
    (harmonicAffineEndRadii D hn).output ≤ ‖outputHalfPlaneCoordinate D ((stableNormalizer hn d).toFun z) -
      (affineOutputAnchor D ((by decide : 1 ≤ 2).trans hn) : ℂ)‖ ↔
      (harmonicAffineEndRadii d hn).output ≤ ‖outputHalfPlaneCoordinate d z -
        (affineOutputAnchor d ((by decide : 1 ≤ 2).trans hn) : ℂ)‖ := by
  unfold affineOutputAnchor
  rw [stableNormalizer_markedDisplacement d hn _ hz,
    harmonicAffineEndRadii_output_of_affine_equiv d D hn hn (Equiv.refl _)
      (stableNormalizationAffine d hn).scale_pos (stableNormalizationAffine_finiteCoordinate d hn)]
  exact mul_le_mul_iff_right₀ (stableNormalizationAffine d hn).scale_pos

/-- Stable normalization preserves the whole selected half-strip, with zero
length shift on both kinds of ends and including the front and boundary edges. -/
theorem stableNormalizer_harmonicChart (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    (stableNormalizer hn d).toFun (((harmonicAffineEndRadii d hn).chart i).toFun p) =
      ((harmonicAffineEndRadii D hn).chart i).toFun p := by
  let R₀ := harmonicAffineEndRadii d hn
  let R := harmonicAffineEndRadii D hn
  let A := stableNormalizationAffine d hn
  let g := stableNormalizer hn d
  have hC : R.center i = A.scale * R₀.center i + A.offset := by
    cases i using Fin.cases with
    | zero => exact stableNormalizationAffine_finiteCoordinate d hn _
    | succ j => exact stableNormalizationAffine_finiteCoordinate d hn j
  have hR : R.radius i = A.scale * R₀.radius i := by
    cases i using Fin.cases with
    | zero =>
      exact harmonicAffineEndRadii_output_of_affine_equiv d D hn hn (Equiv.refl _)
        A.scale_pos (stableNormalizationAffine_finiteCoordinate d hn)
    | succ j =>
      exact harmonicAffineEndRadii_input_of_affine_equiv d D hn hn (Equiv.refl _)
        A.scale_pos (stableNormalizationAffine_finiteCoordinate d hn) j
  let q := Floer.stripExp p.1 p.2
  let w := (R₀.center i : ℂ) + (R₀.radius i : ℂ) * q
  have hw : 0 ≤ w.im := by
    dsimp only [w]
    simpa only [add_im,ofReal_im,mul_im,ofReal_re,zero_mul,add_zero,zero_add] using
      mul_nonneg (R₀.radius_pos i).le (Floer.stripExp_im_nonneg hp)
  have hwD : cayley w ∈ closedDisc := (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hw).1
  have he : (A.scale : ℂ) * w + (A.offset : ℂ) = (R.center i : ℂ) + (R.radius i : ℂ) * q := by
    rw [hC,hR]
    dsimp only [w]
    push_cast
    ring
  have h := stableNormalizer_framedCayley d hn hw
  change (outputFrame D).toFun (g.toFun ((outputFrame d).invFun (cayley w))) =
    cayley ((A.scale : ℂ) * w + (A.offset : ℂ)) at h
  rw [he] at h
  have h' := congrArg (outputFrame D).invFun h
  rw [(outputFrame D).inverse.1 (g.mapsTo_closed ((outputFrame d).mapsTo_closed_inv hwD))] at h'
  rw [R₀.chart_apply i hp, R.chart_apply i hp]
  exact h'

end JainFirst.NativeInterface.V2.MarkedAffineSplice

