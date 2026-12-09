module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredValueTrace
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckPhysicalPolar
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedFrameComplement

/-! The original measured reader is real along both rays after applying
the same physical normalized nodal frame. Both rays meet the same
attaching side of the original closed strip. No angular derivative,
reflected extension, force estimate, or chart existence is asserted. -/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval

/-- This fills the actual two-ray trace field of the marked centre
estimate. For the selected ordinary row the input columns are the
original marked axes composed with the held lift, and their original
zero-centre principal; the same full frame gives the normalized gauge.
The radial set can be the closed retained interval, or its actual apron
if the same already selected columns are valid there. -/
theorem nativeMeasuredMarkedGauge_realTrace_on_angular_rays
    {N E H M : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {A : StripData form}
    {x₀ : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M}
    {centre : C(Sq,M)} {δ : ℝ} {side : Bool} {R : ℝ}
    (Q : ConformalRetainedDiscSection A x₀ lower upper centre δ side 0 (Real.exp (-3*R)))
    (e₀ : (N × N) ≃L[ℝ] E)
    (col : Point → N →L[ℝ] E) (J : Point → E →L[ℝ] E)
    (v : FaceConformalW1p side 0 (Real.exp (-3*R)) δ Q.native.chart.planes)
    (S : Set ℝ) :
    let p := discNeckLogPolar side 0 R
    let q (x θ : ℝ) : Point := (x/R+1/2,θ)
    let g (z : Point) :=
      (markedNodalFullFrame (col z) (J z)).comp (e₀.symm : E →L[ℝ] (N × N))
    let u (y : Point) := Ring.inverse (g (p y)) (Q.readValue v (p y))
    ∀ (_hFrame : ∀ x ∈ S, ∀ θ : ℝ, (θ = 0 ∨ θ = Real.pi) →
        let z := p (q x θ)
        (markedNodalFullFrame (col z) (J z)).IsInvertible ∧
          (col z).range = Q.native.chart.planes side z.1),
      ∀ x ∈ S, (e₀.symm (u (q x 0))).2 = 0 ∧ (e₀.symm (u (q x Real.pi))).2 = 0 := by
  intro p q g u hFrame
  have hRay (x : ℝ) (hx : x ∈ S) (θ : ℝ) (hθ : θ = 0 ∨ θ = Real.pi) :
      (e₀.symm (u (q x θ))).2 = 0 := by
    let z := p (q x θ)
    have hEdge : z.2 = sideTime side := by
      rcases hθ with rfl | rfl
      · exact (discNeckLogPolar_angular_edges side 0 R (x/R+1/2)).1
      · exact (discNeckLogPolar_angular_edges side 0 R (x/R+1/2)).2
    have hz : (z.1, if side then 1 else 0) = z := by
      refine Prod.ext ?_ ?_
      · rfl
      · simpa only [sideTime] using hEdge.symm
    obtain ⟨hInv,hRange⟩ := hFrame x hx θ hθ
    have hV := Q.readValue_mem_native_boundary_plane v side z.1
    rw [hz,← hRange] at hV
    obtain ⟨n,hn⟩ := hV
    change col z n = Q.readValue v z at hn
    obtain ⟨e,he⟩ := hInv
    let T : E ≃L[ℝ] E := e₀.symm.trans e
    let U : (E →L[ℝ] E)ˣ :=
      { val := T.toContinuousLinearMap
        inv := T.symm.toContinuousLinearMap
        val_inv := ContinuousLinearMap.ext T.apply_symm_apply
        inv_val := ContinuousLinearMap.ext T.symm_apply_apply }
    have hUnit : IsUnit (g z) := by
      refine ⟨U, ?_⟩
      apply ContinuousLinearMap.ext
      intro w
      change e (e₀.symm w) = markedNodalFullFrame (col z) (J z) (e₀.symm w)
      exact congrArg (fun L : (N × N) →L[ℝ] E ↦ L (e₀.symm w)) he
    have hFirst : g z (e₀ (n,0)) = Q.readValue v z := by
      change markedNodalFullFrame (col z) (J z) (e₀.symm (e₀ (n,0))) = Q.readValue v z
      rw [e₀.symm_apply_apply]
      simpa only [markedNodalFullFrame,ContinuousLinearMap.coprod_apply,
        ContinuousLinearMap.comp_apply,map_zero,add_zero] using hn
    have hLeft : Ring.inverse (g z) (g z (e₀ (n,0))) = e₀ (n,0) :=
      congrArg (fun L : E →L[ℝ] E ↦ L (e₀ (n,0))) (Ring.inverse_mul_cancel (g z) hUnit)
    change (e₀.symm (Ring.inverse (g z) (Q.readValue v z))).2 = 0
    rw [← hFirst,hLeft,e₀.symm_apply_apply]
  intro x hx
  exact ⟨hRay x hx 0 (Or.inl rfl),hRay x hx Real.pi (Or.inr rfl)⟩

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.nativeMeasuredMarkedGauge_realTrace_on_angular_rays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.nativeMeasuredMarkedGauge_realTrace_on_angular_rays
