module

public import JainFirst.Pairwise.TrineHeightCriticalClassRadial
public import JainFirst.Pairwise.TrineHeightCriticalClass
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Floer.StripParameterInverse
import all JainFirst.StripBubble2Native
import all JainFirst.StripBubble3Boundary

/-!
# Reading the physical neck in the compactified strip

The finite strip coordinate is continuous at the retained boundary point.
The exterior of the original rectangular cut lies outside the corresponding
physical half-disc. These two facts convert the actual radial image estimate
to the precise rectangular estimate required by integral class excision.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 StripCompactness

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

namespace TrineHeightCriticalBoundaryProfile

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {u : ℕ → Strip D input output} (P : TrineHeightCriticalBoundaryProfile u)

/-- Physical radial control produces the actual compact-square exterior
neck estimate, on the original centres, scales, and source sequence. -/
theorem physicalFirstDisc_neckControl_of_radial {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then globalEquators else globalTrine)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d)
    (hNeck : P.PhysicalRadialNeckControl w (d.val 1)) :
    P.PhysicalDiscNeckControl w d := by
  intro η hη
  obtain ⟨b, hb, R, hR, hN⟩ := hNeck η hη
  let t₀ := chordParameter P.point.im
  let z₀ : Square := (stripParameter P.point.re, t₀)
  have him : P.point.im = if upper then 1 else 0 := w.disc_point_im d hd
  have htime : (t₀ : ℝ) = P.point.im := by
    dsimp only [t₀]
    rw [him]
    cases upper <;> norm_num [chordParameter]
  have hread : trineCriticalSquareRead z₀ = P.point := by
    rw [trineCriticalSquareRead_node]
    apply Complex.ext
    · rfl
    · exact htime
  obtain ⟨ρ₀, hρ₀, hlocal⟩ := Metric.continuousAt_iff.1
    (trineCriticalSquareRead_continuousAt P.point.re t₀) (b / 2) (half_pos hb)
  have hfinite : ∀ᶠ z : Square in 𝓝 z₀, (z.1 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (stripParameter_val_mem_Ioo P.point.re))
  obtain ⟨ρ₁, hρ₁, hlocalFinite⟩ := Metric.mem_nhds_iff.1 hfinite
  have hcenter : ∀ᶠ n in atTop, dist (w.center n) P.point < b / 2 :=
    w.center_tendsto.eventually (ball_mem_nhds _ (half_pos hb))
  have hscale : ∀ᶠ n in atTop, w.scale n * (2 * R) < 1 :=
    (show Tendsto (fun n ↦ w.scale n * (2 * R)) atTop (𝓝 0) by
      simpa only [zero_mul] using w.scale_tendsto_zero.mul_const (2 * R)).eventually
      (gt_mem_nhds zero_lt_one)
  refine ⟨min ρ₀ ρ₁, lt_min hρ₀ hρ₁, 2 * R, by positivity, ?_⟩
  filter_upwards [hN, hcenter, hscale] with n hn hc hs
  intro z hz hzz
  have hzFinite : (z.1 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    hlocalFinite (hzz.trans_le (min_le_right _ _))
  let s := finiteStripParameter (z.1 : ℝ)
  have hsread : stripParameter s = z.1 := stripParameter_finiteStripParameter z.1 hzFinite
  let ξ := trineCriticalUnitCoordinate upper (w.center n).re s z.2
  have hξH : ξ ∈ boundaryHalfPlane := trineCriticalUnitCoordinate_halfPlane _ _ _ _
  have hξR : 2 * w.scale n * R ≤ ‖ξ‖ := by
    have h := trineCriticalDiscExterior_radius_le
      (mul_nonneg (w.scale_pos n).le (by positivity : 0 ≤ 2 * R)) hs.le
      (show (stripParameter s, z.2) ∈ trineCriticalDiscExterior upper
        (w.center n).re (w.scale n) (2 * R) by simpa only [hsread] using hz)
    nlinarith only [h]
  have hξnorm : ‖ξ‖ = dist (trineCriticalSquareRead z) (w.center n) := by
    rw [trineCriticalUnitCoordinate_norm]
    congr 1
    apply Complex.ext
    · rfl
    · exact (w.boundary_center d hd n).symm
  have hξb : ‖ξ‖ ≤ b := by
    rw [hξnorm]
    have hnear := hlocal (hzz.trans_le (min_le_left _ _))
    rw [hread] at hnear
    have htri := dist_triangle (trineCriticalSquareRead z) P.point (w.center n)
    rw [dist_comm (w.center n)] at hc
    linarith
  have h := hn ξ hξH hξR hξb
  rw [trineCriticalUnitCoordinate_read] at h
  have hvalue : (P.shiftedSource (w.sub n)).complexMap (⟨s, (z.2 : ℝ)⟩ : ℂ) =
      (P.shiftedSource (w.sub n)).map z := by
    change (P.shiftedSource (w.sub n)).map (stripParameter s, chordParameter (z.2 : ℝ)) = _
    rw [hsread, show chordParameter (z.2 : ℝ) = z.2 from
      projIcc_of_mem zero_le_one z.2.property]
  exact hvalue ▸ h

end TrineHeightCriticalBoundaryProfile

end JainFirst.Pairwise.TrineAmbient
