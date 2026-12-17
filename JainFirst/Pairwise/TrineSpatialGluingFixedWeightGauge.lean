module

public import JainFirst.Pairwise.TrineSpatialSectionHeterogeneousGauge
public import JainFirst.Native.StripAnalysis.StripDirectionalParametrix

/-!
# The actual typed gauge preserves a fixed directional shift

A constant scalar zeroth-order term commutes with the genuine source and
target fibre maps. Its addition leaves the exact product-rule correction
unchanged, so the existing compact-defect theorem applies without any new
smallness condition on the physical strip or its inverse.
-/

public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Point" => ℝ × ℝ
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

/-- The constant real directional shift cancels exactly from the actual
typed fibre product-rule correction. -/
theorem stripTypedFibreCRCorrection_directional
    (A : Point → V →L[ℝ] W) (J' : Point → W →L[ℝ] W)
    (S : Point → V →L[ℝ] V) (S' : Point → W →L[ℝ] W) (a : ℝ) :
    stripTypedFibreCRCorrection A J'
      (fun z ↦ S z - a • ContinuousLinearMap.id ℝ V)
      (fun z ↦ S' z - a • ContinuousLinearMap.id ℝ W) =
        stripTypedFibreCRCorrection A J' S S' := by
  funext z
  ext v
  simp only [stripTypedFibreCRCorrection, add_apply,
    sub_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul]
  abel

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- The full original fixed directional operator transports through the
same typed gauge and the same exponentially decaying compact defect. -/
theorem fredholm_index_stripDirectional_of_typedFibreGauge
    (δ : ℝ) (hδ : 0 ≤ δ) (a : ℝ)
    (P : Bool → ℝ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    (A : StripTypedFibreMap P Q) (B : StripTypedFibreMap Q P)
    (hBA : ∀ᵐ z ∂μ, ∀ v, B.toFun z (A.toFun z v) = v)
    (hAB : ∀ᵐ z ∂μ, ∀ w, A.toFun z (B.toFun z w) = w)
    (J : Point → V →L[ℝ] V) (J' : Point → W →L[ℝ] W)
    (S : Point → V →L[ℝ] V) (S' : Point → W →L[ℝ] W)
    (M : Lp (V × V × V →L[ℝ] V) ∞ μ)
    (M' : Lp (W × W × W →L[ℝ] W) ∞ μ)
    (hM : ∀ᵐ z ∂μ, ∀ q : V × V × V,
      M z q = q.2.1 + J z q.2.2 + S z q.1)
    (hM' : ∀ᵐ z ∂μ, ∀ q : W × W × W,
      M' z q = q.2.1 + J' z q.2.2 + S' z q.1)
    (hJ : ∀ᵐ z ∂μ, ∀ v, J' z (A.toFun z v) = A.toFun z (J z v))
    (hC : MemLp (stripTypedFibreCRCorrection A.toFun J' S S') ∞ μ)
    {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ)
    (hdecay : ∀ᵐ z ∂μ, ‖stripTypedFibreCRCorrection A.toFun J' S S' z‖ ≤
      K * Real.exp (-κ * |z.1|))
    (hFred : (stripJetOperator δ P p (stripDirectionalSymbol M a)).IsFredholm) :
    (stripJetOperator δ Q p (stripDirectionalSymbol M' a)).IsFredholm ∧
      (stripJetOperator δ Q p (stripDirectionalSymbol M' a)).index =
        (stripJetOperator δ P p (stripDirectionalSymbol M a)).index := by
  have hMa : ∀ᵐ z ∂μ, ∀ q : V × V × V,
      stripDirectionalSymbol M a z q = q.2.1 + J z q.2.2 +
        (S z - a • ContinuousLinearMap.id ℝ V) q.1 := by
    filter_upwards [hM, stripDirectionalSymbol_ae M a] with z hm ha
    intro q
    rw [ha, hm]
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.id_apply]
    abel
  have hM'a : ∀ᵐ z ∂μ, ∀ q : W × W × W,
      stripDirectionalSymbol M' a z q = q.2.1 + J' z q.2.2 +
        (S' z - a • ContinuousLinearMap.id ℝ W) q.1 := by
    filter_upwards [hM', stripDirectionalSymbol_ae M' a] with z hm ha
    intro q
    rw [ha, hm]
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.id_apply]
    abel
  have hc := stripTypedFibreCRCorrection_directional A.toFun J' S S' a
  exact fredholm_index_stripJetOperator_of_typedFibreGauge δ hδ P Q hp A B hBA hAB
    J J' (fun z ↦ S z - a • ContinuousLinearMap.id ℝ V)
    (fun z ↦ S' z - a • ContinuousLinearMap.id ℝ W)
    (stripDirectionalSymbol M a) (stripDirectionalSymbol M' a) hMa hM'a hJ
    (hc.symm ▸ hC) hK hκ (hc.symm ▸ hdecay) hFred

end JainFirst.Native.StripAnalysis
