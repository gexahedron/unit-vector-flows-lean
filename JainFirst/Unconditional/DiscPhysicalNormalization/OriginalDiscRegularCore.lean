module

public import JainFirst.Unconditional.DiscPhysicalNormalization.DiscCentre
public import JainFirst.Native.NativeDiscFacePreglueClock
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import all TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# A genuine regular point in every physical disc core window

At each positive scale, every nonempty open physical window inside the
original insertion core contains a point which reads a regular point of
the original marked disc.  The inverse Cayley coordinate sends a small
neighborhood of the corresponding disc point back into that window.
Unique continuation for the same nonconstant holomorphic disc then gives
the regular point.  There is no upper scale cutoff and no replacement of
the marked representative.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscPhysicalNormalization

open Floer Floer.V4 Floer.SplitProduct NativeDiscFacePreglue
  Pairwise.TrineAmbient Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

local notation "Point" => (ℝ × ℝ)

/-- Positive-scale rescaling and the original signed physical coordinate
are exact inverses, on both original boundary sides. -/
theorem rescaledPoint_sideCoordinate_div (side : Bool) (node : ℝ)
    {ε : ℝ} (hε : 0 < ε) (p : Point) :
    rescaledPoint side node ε (sideCoordinate side node p / (ε : ℂ)) = p := by
  apply Prod.ext <;> cases side <;>
    simp [rescaledPoint, sideCoordinate, Complex.div_ofReal_re, Complex.div_ofReal_im] <;>
    field_simp [hε.ne'] <;> ring

/-- Rescaling uses the original physical coordinates continuously. -/
theorem continuous_rescaledPoint (side : Bool) (node ε : ℝ) :
    Continuous (rescaledPoint side node ε) := by
  cases side <;> unfold rescaledPoint <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators} {side : Bool}

/-- Every nonempty open physical core window sees an immersed point of
the literal original disc, at every positive insertion scale. -/
theorem exists_trineFibreDisc_immersed_in_core
    (b : TrineFaceFibre F a x side) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (U : Set Point) (hU : IsOpen U) (hne : U.Nonempty)
    (hStrip : U ⊆ openStrip)
    (hCore : ∀ p ∈ U, ‖sideCoordinate side node p‖ < 1 / 8) :
    ∃ q : ℂ, 0 < q.im ∧ rescaledPoint side node ε q ∈ U ∧
      ‖(ε : ℂ) * q‖ < 1 / 8 ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) triangleModel (fibreDisc b).disc
        (((fibreDisc b).mark : ℂ) * standardCayley q)) := by
  obtain ⟨p₀, hp₀⟩ := hne
  let m : ℂ := (fibreDisc b).mark
  have hmNorm : ‖m‖ = 1 := mem_sphere_zero_iff_norm.1 (fibreDisc b).mark.property
  have hm : m ≠ 0 := by
    intro hzero
    simp [hzero] at hmNorm
  let q₀ : ℂ := sideCoordinate side node p₀ / (ε : ℂ)
  have hq₀ : 0 < q₀.im := by
    change 0 < (sideCoordinate side node p₀ / (ε : ℂ)).im
    rw [Complex.div_ofReal_im, sideCoordinate_im]
    apply div_pos _ hε
    cases side
    · exact (hStrip hp₀).1
    · exact sub_pos.mpr (hStrip hp₀).2
  have hRescale₀ : rescaledPoint side node ε q₀ = p₀ :=
    rescaledPoint_sideCoordinate_div side node hε p₀
  let z₀ : ℂ := m * standardCayley q₀
  have hCayley : ‖standardCayley q₀‖ < 1 :=
    (norm_sub_I_div_add_I_lt_one_iff (add_I_ne_zero_of_im_nonneg hq₀.le)).2 hq₀
  have hz₀ : z₀ ∈ openDisc := by
    change z₀ ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff]
    simpa only [z₀, norm_mul, hmNorm, one_mul] using hCayley
  have hz₀div : z₀ / m = standardCayley q₀ := by
    exact mul_div_cancel_left₀ _ hm
  have hz₀Pole : z₀ / m ≠ 1 := by
    rw [hz₀div]
    exact (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hq₀.le).2
  let inverse (z : ℂ) : ℂ := Complex.I * (1 + z / m) / (1 - z / m)
  have hInverse₀ : inverse z₀ = q₀ := by
    change Complex.I * (1 + z₀ / m) / (1 - z₀ / m) = q₀
    rw [hz₀div]
    exact I_mul_one_add_sub_I_div_add_I_div_one_sub (add_I_ne_zero_of_im_nonneg hq₀.le)
  have hQuotient : ContinuousAt (fun z : ℂ ↦ z / m) z₀ :=
    continuousAt_id.div_const m
  have hInverse : ContinuousAt inverse z₀ :=
    (continuousAt_const.mul (continuousAt_const.add hQuotient)).div
      (continuousAt_const.sub hQuotient) (sub_ne_zero.mpr hz₀Pole.symm)
  have hDiscN : ∀ᶠ z in 𝓝 z₀, z ∈ openDisc := isOpen_ball.mem_nhds hz₀
  have hPoleN : ∀ᶠ z in 𝓝 z₀, z / m ≠ 1 :=
    hQuotient.eventually (isOpen_compl_singleton.mem_nhds hz₀Pole)
  have hImN : ∀ᶠ z in 𝓝 z₀, 0 < (inverse z).im := by
    apply (Complex.continuous_im.continuousAt.comp hInverse).eventually
    exact isOpen_Ioi.mem_nhds (by
      simpa only [Function.comp_apply, hInverse₀, mem_Ioi] using hq₀)
  have hPointN : ∀ᶠ z in 𝓝 z₀, rescaledPoint side node ε (inverse z) ∈ U := by
    apply ((continuous_rescaledPoint side node ε).continuousAt.comp hInverse).eventually
    exact hU.mem_nhds (by simpa only [Function.comp_apply, hInverse₀, hRescale₀] using hp₀)
  obtain ⟨V, hVsub, hV, hz₀V⟩ := _root_.mem_nhds_iff.1
    (hDiscN.and (hPoleN.and (hImN.and hPointN)))
  have hVD : V ⊆ openDisc := fun z hz ↦ (hVsub hz).1
  have hHol := fibreDisc_holomorphic b
  obtain ⟨z, hzV, hRegular⟩ := hHol.exists_regular_mem_open
    (trineFibreDisc_nonconstant b) hV hVD ⟨z₀, hz₀V⟩
  have hz := hVsub hzV
  have hSource : m * standardCayley (inverse z) = z := by
    have hC : standardCayley (inverse z) = z / m :=
      (sub_I_div_add_I_inverse hz.2.1).2
    rw [hC]
    field_simp [hm] <;> ring
  refine ⟨inverse z, hz.2.2.1, hz.2.2.2, ?_, ?_⟩
  · rw [← sideCoordinate_rescaledPoint side node ε (inverse z)]
    exact hCore _ hz.2.2.2
  · change Injective (mfderiv 𝓘(ℝ, ℂ) triangleModel (fibreDisc b).disc
      (m * standardCayley (inverse z)))
    rw [hSource]
    exact (hHol.injective_mfderiv_iff hz.1).2 hRegular

end JainFirst.Unconditional.DiscPhysicalNormalization
