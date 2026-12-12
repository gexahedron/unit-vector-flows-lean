module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeBased

/-! The based endpoint test follows by a constant change of coordinates at the lower point of the original chord. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

open Floer Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Endo" => (V →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "edge" b:max => (ite (b = true) (1 : ℝ) 0)

open TauCeti NativeInterface.V2
open JainFirst.Pairwise.NativeSelectedContinuationFredholm

variable [FiniteDimensional ℝ V]
    {δ : ℝ} {P₀ P₁ : Submodule ℝ V} {Jp Zp : ℝ → V →L[ℝ] V}
    (F : NormalizedEndAttachment δ P₀ P₁ Jp Zp)

local notation "Jet" => V × V × V
local notation "Symbol" => Jet →L[ℝ] V
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem based_signed
    (hJp : ContDiffOn ℝ ∞ Jp Width) (K : ℝ → Endo)
    (hK : ∀ t ∈ Width, ∀ x, Jp t (based F t x) = based F t (K t x))
    (a : ℝ) (ha : |a| ≤ δ) (M : Lp Symbol ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ x : Jet, M z x = x.2.1 + K z.2 x.2.2) :
    (stripJetOperator 0 (fun b (_ : ℝ) ↦ if b = true then
      P₁.comap (based F 1).toLinearMap else P₀.comap (based F 0).toLinearMap)
      4 (stripDirectionalSymbol M a)).IsInvertible := by
  let C := F.gauge 0
  have hJs := contDiffOn_normalizedACS_of_actualGauge F.J Jp F.gauge hJp
    F.gauge_smooth F.inverse_smooth F.principal_intertwines
  have h0 : MapsTo C F.Q₀ (P₀.comap (based F 0).toLinearMap) := by
    intro x hx
    change based F 0 (F.gauge 0 x) ∈ P₀
    rw [based_apply]
    exact F.gauge_lower hx
  have h1 : MapsTo C F.Q₁ (P₁.comap (based F 1).toLinearMap) := by
    intro x hx
    change based F 1 (F.gauge 0 x) ∈ P₁
    rw [based_apply]
    exact F.gauge_upper hx
  have h0' : MapsTo C.symm (P₀.comap (based F 0).toLinearMap) F.Q₀ := by
    intro x hx
    have h := F.inverse_lower (show F.gauge 0 (C.symm x) ∈ P₀ from hx)
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h
  have h1' : MapsTo C.symm (P₁.comap (based F 1).toLinearMap) F.Q₁ := by
    intro x hx
    have h := F.inverse_upper (show F.gauge 1 (C.symm x) ∈ P₁ from hx)
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h
  have hJK (t : ℝ) (ht : t ∈ Width) (v : V) : C (F.J t v) = K t (C v) := by
    apply (based F t).injective
    change based F t (F.gauge 0 (F.J t v)) = based F t (K t (F.gauge 0 v))
    rw [based_apply,← hK t ht,based_apply]
    exact F.principal_intertwines t ht v
  exact signedPhysicalEnd_isInvertible_of_exactNormalizedChord F.form F.J F.J_compatible
    F.J_continuous hJs F.Q₀_lag F.Q₁_lag (F.transverse a (ha.trans_lt F.retained_lt_gap))
    (fun _ ↦ C) contDiffOn_const contDiffOn_const h0 h1 h0' h1' K (fun _ ↦ 0)
    hJK (by intro t ht v; simp) M (by simpa using hM)

end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
