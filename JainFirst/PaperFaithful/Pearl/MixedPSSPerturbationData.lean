module

public import JainFirst.Floer.SinglePuncturePairStructures
public import JainFirst.PaperFaithful.Pearl.MixedPSSEndCharts
public import JainFirst.PaperFaithful.Pearl.StripDataTimeReverse
import all JainFirst.Floer.SinglePuncturePairStructures
import all JainFirst.Floer.StableEndHamiltonians
import all JainFirst.PaperFaithful.Pearl.MixedPSSEndCharts

/-! The mixed PSS one-puncture datum has the chosen ordinary structure
on its attachment region and the prescribed strip profile in physical
end coordinates. This uses the existing smooth compatible interpolation. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl

open Floer Floer.StableEndHamiltonians

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- An open neighborhood of the boundary attachment point on which the
radial end cutoff is zero. Its intersection with the punctured disc
is the attachment region. -/
def mixedPSSAttachmentRegion (d : PolygonDomain 0) : Set ℂ :=
  {z | 3 * (stableRadialEnds d).radius < dist z (d.puncture 0)}

theorem isOpen_mixedPSSAttachmentRegion (d : PolygonDomain 0) :
    IsOpen (mixedPSSAttachmentRegion d) :=
  isOpen_lt continuous_const (continuous_id.dist continuous_const)

/-- Use the antipode of the puncture as an actual marked point on
the remaining boundary arc. -/
theorem mixedPSSAttachmentPoint_mem_side (d : PolygonDomain 0) :
    -d.puncture 0 ∈ d.side 0 := by
  refine ⟨d.angle 0 - Real.pi, ?_, ?_⟩
  · change d.angle 0 - 2 * Real.pi < d.angle 0 - Real.pi ∧
      d.angle 0 - Real.pi < d.angle 0
    constructor <;> linarith only [Real.pi_pos]
  · change Complex.exp (((d.angle 0 - Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((d.angle 0 : ℂ) * Complex.I)
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg_eq_neg_div, div_one]

theorem mixedPSSAttachmentPoint_mem_region (d : PolygonDomain 0) :
    -d.puncture 0 ∈ mixedPSSAttachmentRegion d := by
  have hζ : ‖d.puncture 0‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (d.puncture_mem_discBoundary 0)
  have hd : dist (-d.puncture 0) (d.puncture 0) = 2 := by
    rw [dist_eq_norm, show -d.puncture 0 - d.puncture 0 = (-2 : ℂ) * d.puncture 0 by ring,
      norm_mul, hζ, mul_one, norm_neg]
    norm_num
  change 3 * (stableRadialEnds d).radius < dist (-d.puncture 0) (d.puncture 0)
  rw [hd]
  exact (stableRadialEnds d).radius_lt

theorem mixedPSSAttachmentRegion_mem_nhdsWithin (d : PolygonDomain 0) :
    mixedPSSAttachmentRegion d ∈ 𝓝[d.surface] (-d.puncture 0) :=
  mem_nhdsWithin_of_mem_nhds
    ((isOpen_mixedPSSAttachmentRegion d).mem_nhds (mixedPSSAttachmentPoint_mem_region d))

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  (d : PolygonDomain 0) (out : Bool) (P : StripData form) (hJ : form.Compatible J)

/-- The actual jointly smooth and compatible mixed datum.
The positive physical chart uses the reversed strip-time profile in
the built-in negative source chart. -/
def mixedPSSPolygonData : PolygonData d form :=
  (stableRadialEnds d).singlePuncturePolygonData (if out then P else P.reverseTime) hJ

/-- The stored arity-zero chart has the standard negative parameterization. -/
theorem mixedPSSPolygonData_endChart_toFun :
    ((mixedPSSPolygonData d out P hJ).endChart 0).toFun = mixedPSSEndChart d true := by
  rfl

/-- The full Hamiltonian covector vanishes near the marked attachment and
the compatible structure is exactly the independently chosen local one. -/
theorem mixedPSSPolygonData_attachment {z : ℂ} (hz : z ∈ mixedPSSAttachmentRegion d) (x : M) :
    (mixedPSSPolygonData d out P hJ).hamiltonianForm z x = 0 ∧
      (mixedPSSPolygonData d out P hJ).complexStructure z = J := by
  let C := stableRadialEnds d
  let Q := if out then P else P.reverseTime
  have hfar : 3 * C.radius ≤ dist z (d.puncture 0) := le_of_lt hz
  refine ⟨?_,C.singleStructure_far Q hJ hfar⟩
  apply ContinuousLinearMap.ext
  intro v
  rw [PolygonData.hamiltonianForm_apply]
  change v.re * (polygonData C (fun _ ↦ Q) J hJ).hamiltonianReal z x +
    v.im * (polygonData C (fun _ ↦ Q) J hJ).hamiltonianImag z x = 0
  rw [polygonData_eval]
  simp [oneForm, endCovector, endBump_zero C.radius_pos hfar]

/-- The interpolation obeys the Lagrangian boundary condition on the
whole remaining side. -/
theorem mixedPSSPolygonData_zeroBoundary {z : ℂ} (hz : z ∈ d.side 0) (x : M) :
    (mixedPSSPolygonData d out P hJ).hamiltonianForm z x (Complex.I * z) = 0 := by
  rw [PolygonData.hamiltonianForm_apply]
  exact polygonData_zeroBoundary (stableRadialEnds d) (fun _ ↦ if out then P else P.reverseTime)
    J hJ 0 hz x

/-- In either physical end direction the pullback on the closed
half-strip is exactly the prescribed H(t) dt and J(t). -/
theorem mixedPSSPolygonData_matchesEnd {p : ℝ × ℝ} (hp : p ∈ endHalfStrip out) (x : M) :
    let D := mixedPSSPolygonData d out P hJ
    let e := mixedPSSEndChart d out
    (∀ v : ℝ × ℝ, D.hamiltonianForm (e p) x
      (fderivWithin ℝ e (endHalfStrip out) p v) = v.2 * P.hamiltonian (p.2,x)) ∧
      (D.complexStructure (e p)).toEndomorphism x =
        P.complexStructure.tangentEndomorphism (p.2,x) := by
  let C := stableRadialEnds d
  cases out
  · let q := V4.halfStripReflection p
    have hq : q ∈ endHalfStrip true := halfTurn_mapsTo_negative hp
    have hm := C.singlePuncturePolygonData_matchesEnd P.reverseTime hJ hq x
    change (∀ v : ℝ × ℝ, (C.singlePuncturePolygonData P.reverseTime hJ).hamiltonianForm
      (mixedPSSEndChart d true q) x (fderivWithin ℝ (mixedPSSEndChart d true) (endHalfStrip true) q v) =
      v.2 * P.reverseTime.hamiltonian (q.2,x)) ∧
        ((C.singlePuncturePolygonData P.reverseTime hJ).complexStructure
          (mixedPSSEndChart d true q)).toEndomorphism x =
          P.reverseTime.complexStructure.tangentEndomorphism (q.2,x) at hm
    have ht : 1 - q.2 = p.2 := by
      rcases p with ⟨s,t⟩
      simp [q]
    dsimp only
    constructor
    · intro v
      rw [mixedPSSEndChart_fderivWithin_positive d hp]
      have hv := hm.1 (-v)
      rw [P.reverseTime_hamiltonian, ht] at hv
      change (C.singlePuncturePolygonData P.reverseTime hJ).hamiltonianForm
        (mixedPSSEndChart d true q) x (fderivWithin ℝ (mixedPSSEndChart d true) (endHalfStrip true) q (-v)) =
        v.2 * P.hamiltonian (p.2,x)
      exact hv.trans (by change -v.2 * -P.hamiltonian (p.2,x) = _; ring)
    · exact hm.2.trans (by rw [P.reverseTime_endomorphism, ht])
  · exact C.singlePuncturePolygonData_matchesEnd P hJ hp x

end JainFirst.PaperFaithful.Pearl
