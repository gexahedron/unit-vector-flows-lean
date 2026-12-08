module

public import JainFirst.Floer.StripDomain
public import Mathlib.Topology.Algebra.ConstMulAction

/-! The exact physical rectangles used by the measured disc value
estimate. Both orientations touch the original strip at the chosen
point and use the same positive isotropic dilation. -/

@[expose] public noncomputable section

open Function MeasureTheory Metric Set

namespace JainFirst.Unconditional.DiscNonlinear

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)

/-- The unit comparison box for the existing rectangle Morrey theorem. -/
def faceValueUnitBox : Set Point := Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

def faceValueClosedUnitBox : Set Point := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- Place the comparison box above the sample if false, below if true. -/
def faceValueBoxBase (below : Bool) (z : Point) (ρ : ℝ) : Point :=
  (z.1, if below then z.2 - ρ else z.2)

def faceValueBoxOpen (below : Bool) (z : Point) (ρ : ℝ) : Set Point :=
  Ioo (z.1-ρ) (z.1+ρ) ×ˢ
    Ioo (faceValueBoxBase below z ρ).2 ((faceValueBoxBase below z ρ).2 + ρ)

/-- The actual Euclidean affine chart from the unit comparison box. -/
def faceValueBoxAffine (below : Bool) (z : Point) {ρ : ℝ} (hρ : 0 < ρ) : Point ≃ᵐ Point :=
  ((Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addRight (faceValueBoxBase below z ρ))).toMeasurableEquiv

theorem faceValueBoxAffine_apply (below : Bool) (z : Point) {ρ : ℝ} (hρ : 0 < ρ) (p : Point) :
    faceValueBoxAffine below z hρ p = ρ • p + faceValueBoxBase below z ρ :=
  rfl

theorem faceValueBoxOpen_isOpen (below : Bool) (z : Point) (ρ : ℝ) :
    IsOpen (faceValueBoxOpen below z ρ) := isOpen_Ioo.prod isOpen_Ioo

theorem faceValueBoxAffine_preimage_open (below : Bool) (z : Point) {ρ : ℝ} (hρ : 0 < ρ) :
    (faceValueBoxAffine below z hρ) ⁻¹' faceValueBoxOpen below z ρ = faceValueUnitBox := by
  ext p
  change faceValueBoxAffine below z hρ p ∈ faceValueBoxOpen below z ρ ↔ p ∈ faceValueUnitBox
  rw [faceValueBoxAffine_apply]
  let b := (faceValueBoxBase below z ρ).2
  change ((z.1-ρ < ρ*p.1+z.1 ∧ ρ*p.1+z.1 < z.1+ρ) ∧
      (b < ρ*p.2+b ∧ ρ*p.2+b < b+ρ)) ↔ ((-1 < p.1 ∧ p.1 < 1) ∧ (0 < p.2 ∧ p.2 < 1))
  constructor
  · rintro ⟨⟨hs₀,hs₁⟩,⟨ht₀,ht₁⟩⟩
    exact ⟨⟨(mul_lt_mul_iff_right₀ hρ).1 (by linarith),(mul_lt_mul_iff_right₀ hρ).1 (by linarith)⟩,
      ⟨(mul_lt_mul_iff_right₀ hρ).1 (by linarith),(mul_lt_mul_iff_right₀ hρ).1 (by linarith)⟩⟩
  · rintro ⟨⟨hs₀,hs₁⟩,⟨ht₀,ht₁⟩⟩
    exact ⟨⟨by linarith [(mul_lt_mul_iff_right₀ hρ).2 hs₀],by linarith [(mul_lt_mul_iff_right₀ hρ).2 hs₁]⟩,
      ⟨by linarith [(mul_lt_mul_iff_right₀ hρ).2 ht₀],by linarith [(mul_lt_mul_iff_right₀ hρ).2 ht₁]⟩⟩

/-- The two choices both preserve the exact closed strip and the
sample is the corresponding closed unit-box boundary point. -/
theorem faceValueBox_physical_geometry (below : Bool) {z : Point} (hz : z ∈ Floer.closedStrip)
    {ρ : ℝ} (hρ : 0 < ρ) (hFit : if below then ρ ≤ z.2 else z.2 + ρ ≤ 1) :
    MapsTo (faceValueBoxAffine below z hρ) faceValueClosedUnitBox Floer.closedStrip ∧
    faceValueBoxAffine below z hρ (0, if below then 1 else 0) = z ∧
    faceValueBoxOpen below z ρ ⊆ Floer.openStrip ∧
    faceValueBoxOpen below z ρ ⊆ closedBall z ρ := by
  have hLo : 0 ≤ (faceValueBoxBase below z ρ).2 := by
    cases below
    · exact hz.1
    · exact sub_nonneg.mpr hFit
  have hHi : (faceValueBoxBase below z ρ).2 + ρ ≤ 1 := by
    cases below
    · exact hFit
    · change z.2-ρ+ρ≤1
      linarith [hz.2]
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    rw [faceValueBoxAffine_apply]
    change 0 ≤ ρ*p.2+(faceValueBoxBase below z ρ).2 ∧ ρ*p.2+(faceValueBoxBase below z ρ).2 ≤ 1
    have hp₂ : p.2 ∈ Icc (0:ℝ) 1 := hp.2
    exact ⟨by linarith [mul_nonneg hρ.le hp₂.1],
      by linarith [mul_le_mul_of_nonneg_left hp₂.2 hρ.le]⟩
  · rw [faceValueBoxAffine_apply]
    cases below
    · simp [faceValueBoxBase]
    · apply Prod.ext
      · simp [faceValueBoxBase]
      · change ρ*1+(z.2-ρ) = z.2
        ring
  · intro p hp
    exact ⟨hLo.trans_lt hp.2.1,hp.2.2.trans_le hHi⟩
  · intro p hp
    rw [mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
    refine ⟨abs_le.mpr ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩, abs_le.mpr ?_⟩
    have hp₂ : p.2 ∈ Ioo (faceValueBoxBase below z ρ).2
        ((faceValueBoxBase below z ρ).2+ρ) := hp.2
    cases below
    · change z.2 < p.2 ∧ p.2 < z.2+ρ at hp₂
      exact ⟨by linarith [hp₂.1],by linarith [hp₂.2]⟩
    · change z.2-ρ < p.2 ∧ p.2 < z.2-ρ+ρ at hp₂
      exact ⟨by linarith [hp₂.1],by linarith [hp₂.2]⟩

theorem faceValueBox_choose_orientation {z : Point} {ρ : ℝ} (hρ : ρ ≤ 1/2) :
    ∃ below : Bool, if below then ρ ≤ z.2 else z.2 + ρ ≤ 1 := by
  by_cases ht : z.2 ≤ 1/2
  · exact ⟨false,by change z.2+ρ≤1; linarith⟩
  · exact ⟨true,by change ρ≤z.2; linarith [lt_of_not_ge ht]⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.faceValueBox_physical_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms faceValueBox_physical_geometry
/-- info: 'JainFirst.Unconditional.DiscNonlinear.faceValueBoxAffine_preimage_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms faceValueBoxAffine_preimage_open

end JainFirst.Unconditional.DiscNonlinear
