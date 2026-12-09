module

public import JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierOriginalHalfForcing
public import JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierPhysicalSample
import all JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMarkedHalfMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

/-! The measured forcing row on the retained middle annulus. Its moment uses
the original density before angular integration. The angular projection below
only extends a continuous integrand for parameterized integration; it does not
extend a physical derivative or prescribe either value of the reflected jet. -/

@[expose] public noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Interval Topology ComplexConjugate
namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

local notation "τ" => (2 * Real.pi : ℝ)
local notation "Ang" => AddCircle τ
local notation "K" => Icc (0:ℝ) Real.pi
local instance : Fact (0 < τ) := ⟨by positivity⟩
local notation "Pθ" => (@AddCircle.haarAddCircle τ _)

private theorem forcingMomentRegular (upper:Bool) (R:ℝ) (H:ℝ→ℝ→ℂ)
    (hH:ContinuousOn (Function.uncurry H) ((Icc (-R/2) (R/2)) ×ˢ K)) :
    (∀ x∈Icc (-R/2) (R/2), IntervalIntegrable (fun θ:ℝ=>
      markedLogAnnulusDensity upper 0 R (x/R+1/2,θ)*‖H x θ‖^4) volume 0 Real.pi) ∧
    ContinuousOn (fun x=>markedAngularHalfDensityMoment upper R x (H x)) (Icc (-R/2) (R/2)) := by
  let I:=Icc (-R/2) (R/2)
  let W:ℝ×ℝ→ℝ:=fun z=>markedLogAnnulusDensity upper 0 R (z.1/R+1/2,z.2)*‖H z.1 z.2‖^4
  have hc : ContinuousOn W (I ×ˢ K) := by
    have hd:Continuous (fun z:ℝ×ℝ=>markedLogAnnulusDensity upper 0 R (z.1/R+1/2,z.2)) :=
      (markedLogAnnulusDensity_continuous upper 0 R).comp
        (((continuous_fst.div_const R).add continuous_const).prodMk continuous_snd)
    exact hd.continuousOn.mul (hH.norm.pow 4)
  constructor
  · intro x hx
    let slice : ℝ → ℝ × ℝ := fun θ => (x, θ)
    have hs : Continuous slice :=
      (continuous_const : Continuous (fun _ : ℝ => x)).prodMk
        (continuous_id : Continuous (fun θ : ℝ => θ))
    have hm : MapsTo slice K (I ×ˢ K) := by
      intro θ hθ
      exact ⟨hx, hθ⟩
    have hcSlice : ContinuousOn (W ∘ slice) K :=
      ContinuousOn.comp (f := slice) (g := W) (s := K) (t := I ×ˢ K) hc hs.continuousOn hm
    change IntervalIntegrable (W ∘ slice) volume 0 Real.pi
    exact ContinuousOn.intervalIntegrable_of_Icc Real.pi_pos.le hcSlice
  · let c:ℝ→K:=Set.projIcc 0 Real.pi Real.pi_pos.le
    let V:I→ℝ→ℝ:=fun z t=>W (z.1,(c t:ℝ))
    have hc' : Continuous c := continuous_projIcc
    have hV : Continuous (Function.uncurry V) := by
      exact hc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (hc'.comp continuous_snd))) (fun z=>⟨z.1.property,(c z.2).property⟩)
    have hM : Continuous (fun z:I=>∫ θ in (0:ℝ)..Real.pi, V z θ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hV 0 Real.pi
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : (fun z:I=>markedAngularHalfDensityMoment upper R z.1 (H z.1)) =
        (fun z:I=>∫ θ in (0:ℝ)..Real.pi, V z θ) := by
      funext z
      apply intervalIntegral.integral_congr
      intro θ hθ
      have hθ' : θ∈K := by simpa only [uIcc_of_le Real.pi_pos.le] using hθ
      change W (z.1,θ) = W (z.1,(Set.projIcc 0 Real.pi Real.pi_pos.le θ:ℝ))
      rw [Set.projIcc_of_mem Real.pi_pos.le hθ']
    change Continuous (fun z:I=>markedAngularHalfDensityMoment upper R z.1 (H z.1))
    rwa [he]

/-- For the original forcing U.hx+i U.hθ, construct the physical half-row.
For the certified retained window its unnormalized D-weighted fourth moment is
exactly π times the true native density at π/2 times the probability-Haar moment. -/
theorem markedAngular_actual_forcing_measured_half (upper:Bool) {R a b:ℝ}
    (hap:Icc (-R/2) (R/2)⊆Ioo a b)
    (U:MarkedAngularRadialCore (R/2)) (u ux uθ:ℝ→ℝ→ℂ)
    (hux:ContinuousOn (Function.uncurry ux) ((Ioo a b) ×ˢ K))
    (huθ:ContinuousOn (Function.uncurry uθ) ((Ioo a b) ×ˢ K))
    (hdr:∀ x∈Icc (-R/2) (R/2),∀ θ∈K,HasDerivAt (fun y=>u y θ) (ux x θ) x)
    (hreal:∀ y∈Ioo a b,conj (u y 0)=u y 0 ∧ conj (u y Real.pi)=u y Real.pi)
    (hxrow:∀ x∈Icc (-R/2) (R/2), U.hx x=markedReflectBundle (ux x))
    (hθrow:∀ x∈Icc (-R/2) (R/2), U.hθ x=markedReflectAngularJet (uθ x)) :
    let F:ℝ→Ang→ℂ:=fun x=>(U.hx x:Ang→ℂ)+Complex.I • U.hθ x
    let H:ℝ→ℝ→ℂ:=fun x θ=>ux x θ+Complex.I*uθ x θ
    ∃ AH:MarkedAngularPhysicalHalf upper R F, AH.u=H ∧
      ∀ (_hR:0<R) (_head:Real.exp (-R)<1/8), ∀ x∈Icc (-R/2) (R/2),
        markedAngularHalfDensityMoment upper R x (AH.u x) =
          markedLogAnnulusDensity upper 0 R (x/R+1/2,Real.pi/2) *
            (Real.pi*(∫ θ:Ang,‖F x θ‖^4 ∂Pθ)) := by
  let I:=Icc (-R/2) (R/2)
  let F:ℝ→Ang→ℂ:=fun x=>(U.hx x:Ang→ℂ)+Complex.I • U.hθ x
  let H:ℝ→ℝ→ℂ:=fun x θ=>ux x θ+Complex.I*uθ x θ
  have hH : ContinuousOn (Function.uncurry H) (I ×ˢ K) :=
    (hux.add (continuousOn_const.mul huθ)).mono (fun z hz=>⟨hap hz.1,hz.2⟩)
  have moments:=forcingMomentRegular upper R H hH
  have rows (x:ℝ) (hx:x∈I) := markedAngular_actual_half_forcing hx hap U u ux uθ
    (hux.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ=>⟨hap hx,hθ⟩))
    (huθ.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ=>⟨hap hx,hθ⟩))
    (hdr x hx) hreal (hxrow x hx) (hθrow x hx)
  let AH : MarkedAngularPhysicalHalf upper R F :=
    { u:=H, hl:=fun x hx=>(rows x hx).1, hr:=fun x hx=>(rows x hx).2.1,
      m4:=fun x hx=>(rows x hx).2.2.1, int₁:=fun x hx=>(rows x hx).2.2.2.1,
      int₂:=fun x hx=>(rows x hx).2.2.2.2.1, intH:=fun x hx=>(rows x hx).2.2.2.2.2.1,
      intD:=moments.1, momentCont:=moments.2 }
  refine ⟨AH,rfl,?_⟩
  intro hR head x hx
  have ht : x/R+1/2 ∈ Icc (0:ℝ) 1 := by
    constructor
    · have h: (-1/2:ℝ)≤x/R := (le_div_iff₀ hR).mpr (by linarith [hx.1]); linarith
    · have h: x/R≤(1/2:ℝ) := (div_le_iff₀ hR).mpr (by linarith [hx.2]); linarith
  let D:ℝ→ℝ:=fun θ=>markedLogAnnulusDensity upper 0 R (x/R+1/2,θ)
  have eqD (θ:ℝ) (hθ:θ∈K) : D θ=D (Real.pi/2) :=
    markedLogAnnulusDensity_equal_angle upper 0 hR head ht hθ
      ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hm : (∫ θ:Ang,‖F x θ‖^4 ∂Pθ)=Real.pi⁻¹*(∫ θ in (0:ℝ)..Real.pi,‖H x θ‖^4) :=
    (rows x hx).2.2.2.2.2.2
  calc
    _ = ∫ θ in (0:ℝ)..Real.pi,D (Real.pi/2)*‖H x θ‖^4 := by
      apply intervalIntegral.integral_congr; intro θ hθ
      change D θ*‖H x θ‖^4=D (Real.pi/2)*‖H x θ‖^4
      rw [eqD θ (by simpa only [uIcc_of_le Real.pi_pos.le] using hθ)]
    _ = D (Real.pi/2)*(∫ θ in (0:ℝ)..Real.pi,‖H x θ‖^4) :=
      intervalIntegral.integral_const_mul _ _
    _ = _ := by
      have cancel (t:ℝ) : Real.pi*(Real.pi⁻¹*t)=t := by
        rw [←mul_assoc,mul_inv_cancel₀ Real.pi_ne_zero,one_mul]
      rw [hm,cancel]

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_actual_forcing_measured_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_actual_forcing_measured_half
