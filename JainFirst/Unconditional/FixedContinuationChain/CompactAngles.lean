module

public import JainFirst.Unconditional.FixedContinuationChain.CompactJunction

/-! Choose one spectral angle list at each full Hamiltonian end, then transport it across arbitrary input and output corners. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationChain.Compact

open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open scoped Matrix.Norms.Elementwise

open Floer Floer.V4 Floer.V4.StripProductTransport NativeInterface.V2 Analysis Native.StripAnalysis
open JainFirst.Pairwise JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => (D → R²)
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ωD" => sphereProductForm D
local notation "hωD" => sphereProductForm_isSymplectic D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => (ite (d = true) chordFinish chordStart)
local notation "Endo" => (Fibre →L[ℝ] Fibre)


local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Gauges" => Bool → ℝ → Fibre ≃L[ℝ] Fibre
local notation "Ends" => Bool → Bool → Submodule ℝ Fibre
local notation "Planes" => Bool → ℝ → Submodule ℝ Fibre
local notation "edge" b:max => (ite (b = true) (1 : ℝ) 0)

open Native.Slice.Block (stripConstantPrincipal)
open Pairwise.NativeCylindricalSelectedComparison
open scoped unitInterval
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "Model" n:max => EuclideanSpace ℂ (Fin (n+1))
local instance compactAnglesFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct


open Pairwise.TrineAmbient Pairwise.NativeSelectedStageChainFredholm
open Matrix Matrix.UnitaryGroup
variable {n : ℕ}



open Bundle CategoryTheory
open scoped TauCeti.ComplexManifold

local notation "FC" => (D → ℂ)
local notation "Core" => sphereProductComplexTangentCore D
local notation "Det" => squaredDeterminantCore (sphereProductComplexTangentCore D)
local notation "V" => H (n+1)
local notation "RealV" => realSubspace (Fin (n+1))
local notation "CF" => V ≃L[ℂ] V
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Key" => (I → Target) × (ℝ → Fibre → Fibre)
local notation "Brane" => BraneData (sphereProductModel D) (D → UnitSphere)


open JainFirst.Unconditional.ContinuationActualIndex
open JainFirst.Unconditional.CrossBlock
open GraphTrace
namespace Measured

variable (m : Measured D n)

def HasAngles (d : Bool) (q : Fin (n+1) → ℝ) : Prop :=
  ∃ (Z : Bool → U (n+1)) (L K : O (n+1)),
    (∀ b, (Z b : Mat (n+1)).realImage = m.plane d b) ∧
    (Z false)⁻¹ * Z true = stripOrthogonalComplexification L *
      unitaryTorusHom _ (fun i ↦ Circle.exp (-q i)) * stripOrthogonalComplexification K

theorem has_angles (d : Bool) : ∃ q, m.HasAngles d q := by
  have hLag := m.lagrangian d
  have hT := m.transverse d
  have hRank (b : Bool) : Module.finrank ℝ (m.plane d b) = n + 1 := by
    have h := (hLag b).two_mul_finrank
    have hDim : Module.finrank ℝ (H (n + 1)) = 2 * (n + 1) := by
      rw [finrank_real_eq_two_mul_finrank_complex]
      simp
    rw [hDim] at h
    change 2 * Module.finrank ℝ (m.plane d b) = 2 * (n + 1) at h
    omega
  have hIso (b : Bool) (v : H (n + 1)) (hv : v ∈ m.plane d b) (w : H (n + 1)) (hw : w ∈ m.plane d b) :
      (inner ℂ v w).im = 0 :=
    (m.form_eq v w).trans (SymplecticForm.isIsotropic_iff.mp (hLag b).isIsotropic v hv w hw)
  obtain ⟨_, W, _, _, _, _, hW, _⟩ := exists_stripUnitaryFrames_of_plateau
    (fun b (_ : ℝ) ↦ m.plane d b) (fun _ b ↦ m.plane d b) (fun _ ↦ contDiff_const)
    (fun b _ ↦ hRank b) (fun b _ ↦ hIso b) (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl)
  let Z (b : Bool) := W b false
  have hZ (b : Bool) : (Z b : Mat (n + 1)).realImage = m.plane d b := hW b false
  have hTrans := stripUnitaryPair_end_transverse_of_boundaryFrames (m.plane d) Z hZ hT
  obtain ⟨L, K, q, _, _, hF⟩ := exists_stripUnitaryEnd_oriented_factor ((Z false)⁻¹ * Z true) hTrans
  exact ⟨q,Z,L,K,hZ,hF⟩


theorem common_angles (B : Bool → Brane) :
    ∃ q : Key → Fin (n+1) → ℝ, ∀ (T : Measured D n) d,
      T.SameTraces B → T.HasAngles d (q (T.key d)) := by
  have he (x : Key) : ∃ q : Fin (n+1) → ℝ, ∀ (T : Measured D n) d,
      T.SameTraces B → T.key d = x → T.HasAngles d q := by
    by_cases h : ∃ T : Measured D n, ∃ d, T.SameTraces B ∧ T.key d = x
    · obtain ⟨T,d,hT,rfl⟩ := h
      obtain ⟨q,Z,L,K,hZ,hF⟩ := T.has_angles d
      refine ⟨q,?_⟩
      intro S j hS hx
      obtain ⟨W,hW⟩ := matching_rotation T S d j B hT hS hx.symm
      refine ⟨fun b ↦ W * Z b,L,K,fun b ↦ ?_,?_⟩
      · rw [realImage_unitary_mul, hZ]
        exact hW b
      · rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        exact hF
    exact ⟨0,fun T d hT hx ↦ False.elim (h ⟨T,d,hT,hx⟩)⟩
  choose q hq using he
  exact ⟨q,fun T d hT ↦ hq (T.key d) T d hT rfl⟩

theorem measure (q : Bool → Fin (n+1) → ℝ) (hq : ∀ d, m.HasAngles d (q d)) :
    ∃ (A : Bool → I → CF) (hA : ∀ b, Continuous fun t ↦ (A b t : V →L[ℂ] V)),
      (∀ b s, trineMaslovFramePlane (A b (stripParameter s)) =
        (traces m.g m.P b s).map m.e.toLinearMap) ∧
      (∀ d b, trineMaslovFramePlane (A b (face d)) = m.plane d b) ∧
      (∀ b t, m.form.IsLagrangian (trineMaslovFramePlane (A b t))) ∧
      (m.index : ℝ) * (2 * Real.pi) = complexBoundaryAngle A hA + modal (q false) - modal (q true) := by
  obtain ⟨κ,hκ,hInv⟩ := exists_mixedStageCobordismRelativeEndpointPlaneGap m.form m.compatible
    m.plane m.lagrangian m.transverse
  unfold HasAngles at hq
  choose Z L K hZ hF using hq
  obtain ⟨A,hA,hAP,hAE,hIdx⟩ := prescribed_frames m.form_eq m.compatible m.analytic m.lagrangian
    le_rfl hκ hInv (fun b d ↦ Z d b) L K q (fun b d ↦ hZ d b) hF
  have hEnd (d b : Bool) : (RealV).map ((A b (face d)).toLinearMap.restrictScalars ℝ) = m.plane d b := by
    cases d
    · exact hAE false b
    · exact hAE true b
  have hAL := orderedEnd_compactTrace_lagrangian m.form A _ m.plane m.analytic.lagrangian
    m.lagrangian hAP hEnd
  refine ⟨A,hA,hAP,hEnd,hAL,?_⟩
  have hModal : ((∑ i, (⌊-q false i / Real.pi⌋ - ⌊-q true i / Real.pi⌋) : ℤ) : ℝ) =
      ((∑ i, ⌊-q false i / Real.pi⌋ : ℤ) : ℝ) - ((∑ i, ⌊-q true i / Real.pi⌋ : ℤ) : ℝ) := by
    rw [Finset.sum_sub_distrib]
    push_cast
    ring
  rw [hModal] at hIdx
  unfold index modal
  rw [hIdx]
  ring

end Measured

end JainFirst.Unconditional.FixedContinuationChain.Compact
