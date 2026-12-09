module

public import JainFirst.Pairwise.TrineHeightCriticalClassAttachment
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Floer.StripParameterInverse
import all JainFirst.StripBubble2Native
import all JainFirst.StripBubble3Boundary

/-! # Original compact-square and boundary-affine rectangle coordinates

The existing physical exterior set is retained literally. The elementary
coordinate identities relate it to the same radial neck at the attaching point. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry

open Floer Floer.V4 StripCompactness TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

/-- The inverse physical boundary coordinate, at unit scale. -/
def trineCriticalUnitCoordinate (upper : Bool) (c s : ℝ) (t : CI) : ℂ :=
  if upper then ⟨c - s, 1 - (t : ℝ)⟩ else ⟨s - c, (t : ℝ)⟩

theorem trineCriticalUnitCoordinate_halfPlane (upper : Bool) (c s : ℝ) (t : CI) :
    trineCriticalUnitCoordinate upper c s t ∈ boundaryHalfPlane := by
  cases upper
  · exact t.property.1
  · exact sub_nonneg.2 t.property.2

theorem trineCriticalUnitCoordinate_read (upper : Bool) (c s : ℝ) (t : CI) :
    boundaryAffine upper c 1 (trineCriticalUnitCoordinate upper c s t) =
      (⟨s, (t : ℝ)⟩ : ℂ) := by
  cases upper <;> apply Complex.ext <;> simp [boundaryAffine, trineCriticalUnitCoordinate]

theorem trineCriticalUnitCoordinate_norm (upper : Bool) (c s : ℝ) (t : CI) :
    ‖trineCriticalUnitCoordinate upper c s t‖ =
      dist (⟨s, (t : ℝ)⟩ : ℂ) (⟨c, if upper then 1 else 0⟩ : ℂ) := by
  cases upper
  · rw [dist_eq_norm]
    congr 1
    apply Complex.ext <;> simp [trineCriticalUnitCoordinate]
  · rw [dist_comm, dist_eq_norm]
    congr 1

/-- Every point of the literal rectangular exterior has physical radius
at least the cut scale. This includes all three matching seam edges. -/
theorem trineCriticalDiscExterior_radius_le {upper : Bool} {c a R s : ℝ}
    {t : CI} (haR : 0 ≤ a * R) (haR1 : a * R ≤ 1)
    (hz : (stripParameter s, t) ∈ trineCriticalDiscExterior upper c a R) :
    a * R ≤ ‖trineCriticalUnitCoordinate upper c s t‖ := by
  have hl (h : stripParameter s ≤ stripParameter (c - a * R)) : a * R ≤ |s - c| := by
    have hs := stripParameter_strictMono.le_iff_le.1 h
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hr (h : stripParameter (c + a * R) ≤ stripParameter s) : a * R ≤ |s - c| := by
    have hs := stripParameter_strictMono.le_iff_le.1 h
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hreal : |s - c| ≤ ‖trineCriticalUnitCoordinate upper c s t‖ := by
    have h := abs_re_le_norm (trineCriticalUnitCoordinate upper c s t)
    cases upper
    · exact h
    · change |c - s| ≤ _ at h
      rwa [abs_sub_comm] at h
  cases upper with
  | false =>
      rcases hz with (⟨hz, _⟩ | ⟨hz, _⟩) | ⟨_, hz⟩
      · exact (hl hz).trans hreal
      · exact (hr hz).trans hreal
      · have ht : a * R ≤ (t : ℝ) := by
          have hparam : chordParameter (a * R) = ⟨a * R, haR, haR1⟩ :=
            projIcc_of_mem zero_le_one ⟨haR, haR1⟩
          rw [hparam] at hz
          exact hz
        exact ht.trans ((le_abs_self _).trans (abs_im_le_norm _))
  | true =>
      rcases hz with (⟨hz, _⟩ | ⟨hz, _⟩) | ⟨_, hz⟩
      · exact (hl hz).trans hreal
      · exact (hr hz).trans hreal
      · have ht : (t : ℝ) ≤ 1 - a * R := by
          have hparam : chordParameter (1 - a * R) =
              ⟨1 - a * R, by linarith, by linarith⟩ :=
            projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩
          rw [hparam] at hz
          exact hz
        have hbound : a * R ≤ 1 - (t : ℝ) := by linarith
        exact hbound.trans ((le_abs_self _).trans (abs_im_le_norm _))

/-- The literal finite source point read from the compactified square. -/
def trineCriticalSquareRead (z : Square) : ℂ :=
  ⟨finiteStripParameter (z.1 : ℝ), (z.2 : ℝ)⟩

theorem trineCritical_finiteStripParameter (s : ℝ) :
    finiteStripParameter (stripParameter s : ℝ) = s := by
  apply stripParameter_strictMono.injective
  exact stripParameter_finiteStripParameter _ (stripParameter_val_mem_Ioo _)

theorem trineCriticalSquareRead_node (s : ℝ) (t : CI) :
    trineCriticalSquareRead (stripParameter s, t) = (⟨s, (t : ℝ)⟩ : ℂ) := by
  simp only [trineCriticalSquareRead, trineCritical_finiteStripParameter]

theorem trineCriticalSquareRead_continuousAt (s : ℝ) (t : CI) :
    ContinuousAt trineCriticalSquareRead (stripParameter s, t) := by
  have hfirst : ContinuousAt (fun z : Square ↦ (z.1 : ℝ)) (stripParameter s, t) :=
    continuous_subtype_val.continuousAt.comp continuous_fst.continuousAt
  have hsecond : ContinuousAt (fun z : Square ↦ (z.2 : ℝ)) (stripParameter s, t) :=
    continuous_subtype_val.continuousAt.comp continuous_snd.continuousAt
  have hinv : ContinuousAt finiteStripParameter (stripParameter s : ℝ) :=
    (contDiffOn_finiteStripParameter (n := ∞)).continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds (stripParameter_val_mem_Ioo s))
  have hf : ContinuousAt (fun z : Square ↦ finiteStripParameter (z.1 : ℝ))
      (stripParameter s, t) := ContinuousAt.comp' (g := finiteStripParameter)
        (f := fun z : Square ↦ (z.1 : ℝ)) hinv hfirst
  have hR : ContinuousAt (fun z : Square ↦ (finiteStripParameter (z.1 : ℝ) : ℂ))
      (stripParameter s, t) := ContinuousAt.comp' (g := Complex.ofReal)
        (f := fun z : Square ↦ finiteStripParameter (z.1 : ℝ))
        Complex.continuous_ofReal.continuousAt hf
  have hT : ContinuousAt (fun z : Square ↦ ((z.2 : ℝ) : ℂ)) (stripParameter s, t) :=
    ContinuousAt.comp' (g := Complex.ofReal) (f := fun z : Square ↦ (z.2 : ℝ))
      Complex.continuous_ofReal.continuousAt hsecond
  have h := hR.add (hT.mul_const Complex.I)
  convert h using 1
  funext z
  apply Complex.ext <;> simp [trineCriticalSquareRead]

end JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry
