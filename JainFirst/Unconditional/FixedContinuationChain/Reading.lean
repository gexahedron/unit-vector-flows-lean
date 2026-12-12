module

public import JainFirst.Unconditional.CrossBlock.Energy.ChordAngles
public import JainFirst.Unconditional.ContinuationActualIndex.ActualMeasuredCompactSpliceGauge
public import JainFirst.Native.StripAnalysis.StripUnfrozenBoundaryFrames

/-! A measured reading of a single normalized end. Only a common
unitary comparison on the two labels, commuting with the shear, is
needed to make one choice of angles for a whole collection of readings.
The factorization follows CrossBlock.Energy.ChordAngles. -/

@[expose] public noncomputable section

open Bundle Function Manifold Matrix Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise

namespace JainFirst.Unconditional.FixedContinuationChain

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.StripAnalysis JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 150000

open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Unconditional.ContinuationActualIndex

variable {D : Type} [Fintype D] {n : ℕ}
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "MatR" n:max => Matrix (Fin n) (Fin n) ℝ
local notation "edge" d:max => (ite (d = true) chordFinish chordStart)
local notation "V" => H (n+1)
local notation "RealV" => realSubspace (Fin (n+1))
local notation "CF" => V ≃L[ℂ] V
attribute [local instance] complexEuclideanRealInnerProduct

structure EndReading (D : Type) (n : ℕ) where
  coords : ((ℂ × (R² × R²)) × (D → R²)) ≃L[ℝ] H (n+1)
  gain : ℝ
  plane : Bool → Submodule ℝ (H (n+1))
  form : SymplecticForm (H (n+1))
  form_eq : ∀ x y, (inner ℂ x y).im = form x y
  lagrangian : ∀ b, form.IsLagrangian (plane b)
  transverse : Disjoint (plane false) (plane true)

namespace EndReading

def Related (T S : EndReading D n) : Prop :=
  T.gain = S.gain ∧
  ∃ (W : U (n+1)) (C : Fibre ≃L[ℝ] Fibre),
    (∀ a x, C (continuationIndexFibreShear a x) = continuationIndexFibreShear a (C x)) ∧
    (∀ x, stripUnitaryComplexFrame W (T.coords x) = S.coords (C x)) ∧
    ∀ b, (T.plane b).map ((stripUnitaryComplexFrame W).toLinearMap.restrictScalars ℝ) = S.plane b

def HasAngles (T : EndReading D n) (q : Fin (n+1) → ℝ) : Prop :=
  ∃ (Z : Bool → U (n+1)) (L K : O (n+1)),
    (∀ b, (Z b : Mat (n+1)).realImage = T.plane b) ∧
    (Z false)⁻¹ * Z true = stripOrthogonalComplexification L *
      unitaryTorusHom _ (fun i ↦ Circle.exp (-q i)) * stripOrthogonalComplexification K

omit [Fintype D] in
theorem has_angles (T : EndReading D n) : ∃ q, T.HasAngles q := by
  have hLag := T.lagrangian
  have hT := T.transverse
  have hRank (b : Bool) : Module.finrank ℝ (T.plane b) = n + 1 := by
    have h := (hLag b).two_mul_finrank
    have hDim : Module.finrank ℝ (H (n + 1)) = 2 * (n + 1) := by
      rw [finrank_real_eq_two_mul_finrank_complex]
      simp
    rw [hDim] at h
    omega
  have hIso (b : Bool) (v : H (n + 1)) (hv : v ∈ T.plane b) (w : H (n + 1)) (hw : w ∈ T.plane b) :
      (inner ℂ v w).im = 0 :=
    (T.form_eq v w).trans (SymplecticForm.isIsotropic_iff.mp (hLag b).isIsotropic v hv w hw)
  obtain ⟨_, W, _, _, _, _, hW, _⟩ := exists_stripUnitaryFrames_of_plateau
    (fun b (_ : ℝ) ↦ T.plane b) (fun _ b ↦ T.plane b) (fun _ ↦ contDiff_const)
    (fun b _ ↦ hRank b) (fun b _ ↦ hIso b) (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl)
  let Z (b : Bool) := W b false
  have hZ (b : Bool) : (Z b : Mat (n + 1)).realImage = T.plane b := hW b false
  have hTrans := stripUnitaryPair_end_transverse_of_boundaryFrames T.plane Z hZ hT
  obtain ⟨L, K, q, _, _, hF⟩ := exists_stripUnitaryEnd_oriented_factor ((Z false)⁻¹ * Z true) hTrans
  exact ⟨q,Z,L,K,hZ,hF⟩

omit [Fintype D] in
theorem Related.transport {T S : EndReading D n} (h : T.Related S)
    {q : Fin (n+1) → ℝ} (ht : T.HasAngles q) : S.HasAngles q := by
  obtain ⟨_,W,_,_,_,hW⟩ := h
  obtain ⟨Z,L,K,hZ,hF⟩ := ht
  refine ⟨fun b ↦ W * Z b,L,K,fun b ↦ ?_,?_⟩
  · rw [realImage_unitary_mul, hZ]
    exact hW b
  · rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact hF

omit [Fintype D] in
theorem common_angles {X : Type} (P : X → EndReading D n → Prop)
    (h : ∀ x T S, P x T → P x S → T.Related S) :
    ∃ q : X → Fin (n+1) → ℝ, ∀ x T, P x T → T.HasAngles (q x) := by
  have he (x : X) : ∃ q : Fin (n+1) → ℝ, ∀ T, P x T → T.HasAngles q := by
    by_cases hn : ∃ T, P x T
    · obtain ⟨T,ht⟩ := hn
      obtain ⟨q,hq⟩ := T.has_angles
      exact ⟨q,fun S hs ↦ (h x T S ht hs).transport hq⟩
    exact ⟨0,fun S hs ↦ False.elim (hn ⟨S,hs⟩)⟩
  choose q hq using he
  exact ⟨q,hq⟩

end EndReading

end JainFirst.Unconditional.FixedContinuationChain
