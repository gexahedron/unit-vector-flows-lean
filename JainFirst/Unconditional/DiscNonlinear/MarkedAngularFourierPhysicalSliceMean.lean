module

public import JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierReflectedStrongJets
import all JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierReflectedStrongJets
public import JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierWindowNumerator
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The normalized Haar zero mode of one actual real-trace half-slice.
Both the raw and centered bundles use the same physical angular field;
the marked density is not involved in this linear zero-mode readback. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate Interval

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "τ" => (2 * Real.pi : ℝ)
local notation "Ang" => AddCircle τ
local notation "K" => Icc (0 : ℝ) Real.pi
local instance : Fact (0 < τ) := ⟨by positivity⟩
local notation "Pθ" => (@AddCircle.haarAddCircle τ _)

/-- Reuse the exact reflected-sector evaluation of the existing bundle,
including its real-trace convention at both original rays. -/
private theorem reflectedSlice_sector {f : ℝ → ℂ}
    (hf : ContinuousOn f K) (h₀ : conj (f 0) = f 0) (hπ : conj (f Real.pi) = f Real.pi)
    {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) τ) :
    markedReflectBundle f (θ : Ang) = markedReflectSectorValue f θ :=
  reflectBundle_eval hf h₀ hπ hθ

private theorem reflectedSlice_closedHalf {f : ℝ → ℂ}
    (hf : ContinuousOn f K) (h₀ : conj (f 0) = f 0) (hπ : conj (f Real.pi) = f Real.pi)
    {θ : ℝ} (hθ : θ ∈ K) :
    markedReflectBundle f (θ : Ang) = f θ := by
  have ht : θ ∈ Ico (0 : ℝ) τ := ⟨hθ.1,by linarith [hθ.2,Real.pi_pos]⟩
  rw [reflectedSlice_sector hf h₀ hπ ht]
  by_cases h : θ < Real.pi
  · exact ite_eq_left h
  · have hh : θ = Real.pi := le_antisymm hθ.2 (le_of_not_gt h)
    subst θ
    simpa only [markedReflectSectorValue,lt_irrefl,ite_false,show τ - Real.pi = Real.pi by ring]
      using hπ

/-- The factor 2 from the two sectors cancels the 2 in Haar normalization.
The entire imaginary half-integral cancels against its conjugate, with both
physical ray values retained by the real-trace reflection. -/
theorem markedAngular_reflected_wholeMean_eq_realHalfMean (f : ℝ → ℂ)
    (hf : ContinuousOn f K) (h₀ : conj (f 0) = f 0) (hπ : conj (f Real.pi) = f Real.pi) :
    (∫ θ : Ang, markedReflectBundle f θ ∂Pθ) =
      ((Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (f θ).re : ℝ) : ℂ) := by
  let F := markedReflectBundle f
  let z : ℝ → ℂ := fun θ ↦ F (θ : Ang)
  have hz : Continuous z := F.continuous.comp (AddCircle.continuous_mk' τ)
  have hp : Real.pi ≤ τ := by linarith [Real.pi_pos]
  have hfI : IntervalIntegrable f volume 0 Real.pi :=
    ContinuousOn.intervalIntegrable_of_Icc Real.pi_pos.le hf
  have hz₁ : IntervalIntegrable z volume 0 Real.pi := hz.intervalIntegrable 0 Real.pi
  have hz₂ : IntervalIntegrable z volume Real.pi τ := hz.intervalIntegrable Real.pi τ
  have hl : (∫ θ in (0 : ℝ)..Real.pi, z θ) = ∫ θ in (0 : ℝ)..Real.pi, f θ :=
    intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le
      (fun θ hθ ↦ reflectedSlice_closedHalf hf h₀ hπ (Ioo_subset_Icc_self hθ))
  have hr : (∫ θ in Real.pi..τ, z θ) = ∫ θ in Real.pi..τ, conj (f (τ - θ)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hp
    intro θ hθ
    have ht : θ ∈ Ico (0 : ℝ) τ := ⟨Real.pi_pos.le.trans hθ.1.le,hθ.2⟩
    change F (θ : Ang) = _
    rw [reflectedSlice_sector hf h₀ hπ ht]
    exact ite_eq_right (not_lt.mpr hθ.1.le)
  have hFlip : (∫ θ in Real.pi..τ, conj (f (τ - θ))) =
      ∫ θ in (0 : ℝ)..Real.pi, conj (f θ) := by
    have hπ' : τ - Real.pi = Real.pi := by ring
    simpa only [sub_self,hπ'] using
      intervalIntegral.integral_comp_sub_left (a := Real.pi) (b := τ) (fun θ : ℝ ↦ conj (f θ)) τ
  have hConj : (∫ θ in (0 : ℝ)..Real.pi, conj (f θ)) =
      conj (∫ θ in (0 : ℝ)..Real.pi, f θ) :=
    Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hfI
  have hRe : (∫ θ in (0 : ℝ)..Real.pi, f θ).re =
      ∫ θ in (0 : ℝ)..Real.pi, (f θ).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hfI).symm
  have hF := AddCircle.intervalIntegral_preimage τ 0 (fun θ : Ang ↦ F θ)
  simp only [zero_add] at hF
  change (∫ θ : Ang, F θ ∂Pθ) = _
  rw [AddCircle.integral_haarAddCircle,← hF]
  change τ⁻¹ • (∫ θ in (0 : ℝ)..τ, z θ) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hz₁ hz₂,hl,hr,hFlip,hConj,
    Complex.add_conj,hRe]
  apply Complex.ext
  · simp only [Complex.smul_re,Complex.ofReal_re,smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  · simp

private theorem markedReflectBundle_sub_real {f g : ℝ → ℂ} {c : ℝ}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (h₀ : conj (f 0) = f 0) (hπ : conj (f Real.pi) = f Real.pi)
    (g₀ : conj (g 0) = g 0) (gπ : conj (g Real.pi) = g Real.pi)
    (h : ∀ θ ∈ K, g θ = f θ - (c : ℂ)) :
    markedReflectBundle f - ContinuousMap.const Ang (c : ℂ) = markedReflectBundle g := by
  apply ContinuousMap.ext
  intro t
  let θ := AddCircle.equivIco τ (0 : ℝ) t
  have hθ : (θ : ℝ) ∈ Ico (0 : ℝ) τ := by simpa only [zero_add] using θ.property
  have hcoe : ((θ : ℝ) : Ang) = t := AddCircle.coe_equivIco
  rw [← hcoe]
  change markedReflectBundle f ((θ : ℝ) : Ang) - (c : ℂ) =
    markedReflectBundle g ((θ : ℝ) : Ang)
  rw [reflectedSlice_sector hf h₀ hπ hθ,reflectedSlice_sector hg g₀ gπ hθ]
  by_cases hlt : (θ : ℝ) < Real.pi
  · simpa only [markedReflectSectorValue,ite_eq_left hlt] using
      (h θ ⟨hθ.1,hlt.le⟩).symm
  · have hmirror : τ - (θ : ℝ) ∈ K :=
      ⟨by linarith [hθ.2],by linarith [le_of_not_gt hlt]⟩
    simp only [markedReflectSectorValue,ite_eq_right hlt,h _ hmirror,map_sub,Complex.conj_ofReal]

/-- At the same original physical log slice, reflect the exact basis
coordinate and subtract its exact normalized Haar zero mode. The same
`e₀` and field `u` give the physical mean and the centered closed half.
In the marked native caller, `u y = (g (p y))⁻¹ (Q.readValue v (p y))`
for the retained `Q`; its two actual real traces supply `h₀` and `hπ`. -/
theorem markedAngular_reflectedBasisMean_eq_originalHalfSlice
    {N E ι : Type} [Fintype ι]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e₀ : (N × N) ≃L[ℝ] E) (b : Module.Basis ι ℝ N)
    (R x : ℝ) (u : ℝ × ℝ → E)
    (hu : ContinuousOn (fun θ ↦ u (1 / 2 + x / R,θ)) K)
    (h₀ : (e₀.symm (u (1 / 2 + x / R,0))).2 = 0)
    (hπ : (e₀.symm (u (1 / 2 + x / R,Real.pi))).2 = 0)
    (i : ι) :
    let v : ℝ → E := fun θ ↦ u (1 / 2 + x / R,θ)
    let m : N := Real.pi⁻¹ • ∫ θ in (0 : ℝ)..Real.pi, (e₀.symm (v θ)).1
    let β (w : E) : ℂ := ⟨b.repr (e₀.symm w).1 i,b.repr (e₀.symm w).2 i⟩
    let f : ℝ → ℂ := β ∘ v
    let k : ℝ → ℂ := fun θ ↦ β (v θ - e₀ (m,0))
    (∫ θ : Ang, markedReflectBundle f θ ∂Pθ) = (b.repr m i : ℂ) ∧
      markedAngularSliceComplement (markedReflectBundle f) = markedReflectBundle k ∧
      ∀ θ ∈ K, markedReflectBundle f (θ : Ang) = f θ ∧
        markedReflectBundle k (θ : Ang) = k θ := by
  let : FiniteDimensional ℝ N := b.finiteDimensional_of_finite
  let v : ℝ → E := fun θ ↦ u (1 / 2 + x / R,θ)
  let m : N := Real.pi⁻¹ • ∫ θ in (0 : ℝ)..Real.pi, (e₀.symm (v θ)).1
  let β (w : E) : ℂ := ⟨b.repr (e₀.symm w).1 i,b.repr (e₀.symm w).2 i⟩
  let f : ℝ → ℂ := β ∘ v
  let k : ℝ → ℂ := fun θ ↦ β (v θ - e₀ (m,0))
  let C : N →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  have hC (a : N) : C a = b.repr a i := rfl
  have hv : ContinuousOn (fun θ ↦ e₀.symm (v θ)) K :=
    e₀.symm.continuous.comp_continuousOn hu
  have hv₁ : ContinuousOn (fun θ ↦ (e₀.symm (v θ)).1) K := continuous_fst.comp_continuousOn hv
  have hv₂ : ContinuousOn (fun θ ↦ (e₀.symm (v θ)).2) K := continuous_snd.comp_continuousOn hv
  have hf : ContinuousOn f K := by
    have hc₁ := C.continuous.comp_continuousOn hv₁
    have hc₂ := C.continuous.comp_continuousOn hv₂
    refine (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hc₁.prodMk hc₂)).congr ?_
    intro θ _
    change Complex.mk (b.repr (e₀.symm (v θ)).1 i) (b.repr (e₀.symm (v θ)).2 i) =
      Complex.equivRealProdCLM.symm (C (e₀.symm (v θ)).1,C (e₀.symm (v θ)).2)
    simp only [Complex.mk_eq_add_mul_I,Complex.equivRealProdCLM_symm_apply,hC]
  have hreal₀ : conj (f 0) = f 0 := Complex.conj_eq_iff_im.mpr (by
    change b.repr (e₀.symm (v 0)).2 i = 0
    simp only [v,h₀,map_zero,Finsupp.zero_apply])
  have hrealπ : conj (f Real.pi) = f Real.pi := Complex.conj_eq_iff_im.mpr (by
    change b.repr (e₀.symm (v Real.pi)).2 i = 0
    simp only [v,hπ,map_zero,Finsupp.zero_apply])
  have hVI : IntervalIntegrable (fun θ ↦ (e₀.symm (v θ)).1) volume 0 Real.pi :=
    ContinuousOn.intervalIntegrable_of_Icc Real.pi_pos.le hv₁
  have hm : Real.pi⁻¹ * (∫ θ in (0 : ℝ)..Real.pi, (f θ).re) = b.repr m i := by
    change Real.pi⁻¹ * (∫ θ in (0 : ℝ)..Real.pi, C (e₀.symm (v θ)).1) = C m
    rw [C.intervalIntegral_comp_comm hVI]
    exact (C.map_smul Real.pi⁻¹ (∫ θ in (0 : ℝ)..Real.pi, (e₀.symm (v θ)).1)).symm
  have hMean : (∫ θ : Ang, markedReflectBundle f θ ∂Pθ) = (b.repr m i : ℂ) :=
    (markedAngular_reflected_wholeMean_eq_realHalfMean f hf hreal₀ hrealπ).trans
      (congrArg (fun a : ℝ ↦ (a : ℂ)) hm)
  have hsub (θ : ℝ) : e₀.symm (v θ - e₀ (m,0)) = e₀.symm (v θ) - (m,0) := by
    simp only [map_sub,e₀.symm_apply_apply]
  have hk (θ : ℝ) : k θ = f θ - (b.repr m i : ℂ) := by
    apply Complex.ext
    · change b.repr (e₀.symm (v θ - e₀ (m,0))).1 i =
        (f θ - (b.repr m i : ℂ)).re
      rw [hsub]
      simp only [f,β,Function.comp_apply,Complex.sub_re,Complex.ofReal_re,Prod.fst_sub,
        map_sub,Finsupp.sub_apply]
    · change b.repr (e₀.symm (v θ - e₀ (m,0))).2 i =
        (f θ - (b.repr m i : ℂ)).im
      rw [hsub]
      simp only [f,β,Function.comp_apply,Complex.sub_im,Complex.ofReal_im,Prod.snd_sub,sub_zero]
  have hkc : ContinuousOn k K := (hf.sub continuousOn_const).congr (fun θ _ ↦ hk θ)
  have hkr₀ : conj (k 0) = k 0 := by
    rw [hk,map_sub,hreal₀,Complex.conj_ofReal]
  have hkrπ : conj (k Real.pi) = k Real.pi := by
    rw [hk,map_sub,hrealπ,Complex.conj_ofReal]
  refine ⟨hMean,?_,fun θ hθ ↦ ⟨reflectedSlice_closedHalf hf hreal₀ hrealπ hθ,
    reflectedSlice_closedHalf hkc hkr₀ hkrπ hθ⟩⟩
  rw [markedAngularSliceComplement,hMean]
  exact markedReflectBundle_sub_real hf hkc hreal₀ hrealπ hkr₀ hkrπ (fun θ _ ↦ hk θ)

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_reflected_wholeMean_eq_realHalfMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_reflected_wholeMean_eq_realHalfMean

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_reflectedBasisMean_eq_originalHalfSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_reflectedBasisMean_eq_originalHalfSlice
