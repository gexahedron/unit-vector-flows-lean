module

public import JainFirst.Analysis.SmoothShiftObservationIntegral

/-! Compact physical observations are jointly smooth around an arbitrary
fixed shift, not just around the origin of a chosen slice. -/

public noncomputable section

open MeasureTheory Metric Set
open scoped BoundedContinuousFunction ContDiff

namespace JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)

variable {X Z F W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Around an arbitrary shift, recenter the smooth compactly supported
kernel before applying the uniform compact-source integral theorem. -/
theorem contDiff_raw_shiftObservationIntegral
    (background : Point →ᵇ Z) (read : X →L[ℝ] (Point →ᵇ F))
    (physical : Z × F → W) (hphysical : ContDiff ℝ ∞ physical)
    (K : Point × W → ℝ) (hK : ContDiff ℝ ∞ K)
    (C : Set Point) (hC : IsCompact C)
    (hKS : ∀ z w, z ∉ C → K (z, w) = 0) (e : Point) :
    ContDiff ℝ ∞ (fun q : ℝ × X ↦
      ∫ z : Point, K (z - q.1 • e, physical (background z, read q.2 z))) := by
  apply contDiff_iff_contDiffAt.2
  intro q₀
  let c : Point := q₀.1 • e
  let C' := (fun z : Point ↦ z + c) '' C
  have hC' : IsCompact C' := hC.image (continuous_id.add continuous_const)
  let K' (p : Point × W) := K (p.1 - c,p.2)
  have hK' : ContDiff ℝ ∞ K' :=
    hK.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have hKS' (z : Point) (w : W) (hz : z ∉ C') : K' (z,w) = 0 := by
    apply hKS
    intro hz'
    exact hz ⟨z-c,hz',sub_add_cancel z c⟩
  let I' (q : ℝ × X) :=
    ∫ z : Point, K' (z - q.1 • e, physical (background z, read q.2 z))
  have hI := contDiffOn_raw_shiftObservationIntegral background read physical hphysical
    K' hK' C' hC' hKS' e
  let T (q : ℝ × X) : ℝ × X := (q.1-q₀.1,q.2)
  have hT : ContDiff ℝ ∞ T :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  have hT₀ : T q₀ ∈ ball (0 : ℝ) 1 ×ˢ (univ : Set X) := by
    simp [T]
  have h := (hI.contDiffAt
    ((isOpen_ball.prod isOpen_univ).mem_nhds hT₀)).comp q₀ hT.contDiffAt
  have heq : I' ∘ T = (fun q : ℝ × X ↦
      ∫ z : Point, K (z - q.1 • e, physical (background z, read q.2 z))) := by
    funext q
    change (∫ z : Point, K ((z - (q.1-q₀.1) • e) - c,
      physical (background z, read q.2 z))) = _
    simp only [c, sub_sub, ← add_smul, sub_add_cancel]
  exact heq ▸ h

end JainFirst.Analysis

/-- info: 'JainFirst.Analysis.contDiff_raw_shiftObservationIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.contDiff_raw_shiftObservationIntegral
