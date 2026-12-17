module

public import JainFirst.Pairwise.NativeCylindricalGraphSupport
public import JainFirst.Pairwise.StageBraneGeometry
import all TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# The actual untouched stage in the cylindrical graph ambient

Removing the selected edge changes only the coordinate index.  The remaining
brane is constructed from the original antidiagonal/equator stage on the
remaining edges.  Its parametrization has exactly `remainingStage edge s` as
range, and the coordinate change preserves the full sum of sphere forms.
Thus neither its smoothness nor its Lagrangian property is a supplied input.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.CylindricalGraphBraneAttachment

open Floer Floer.V4 NativeInterface.V2 NativeCylindricalGraph NativeCylindricalReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)

/-- The original edges other than the edge replaced by the trace. -/
abbrev RemainingEdge := {f : E // f ≠ edge}

/-- The two darts of each untouched edge, in their original positions. -/
def remainingDartEquiv : Dart (RemainingEdge edge) ≃ RemainingDart edge where
  toFun d := ⟨(d.1.val, d.2), d.1.property⟩
  invFun d := (⟨d.val.1, d.property⟩, d.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Precisely the original active edges which remain after removing `edge`. -/
def remainingActive (s : Finset E) : Finset (RemainingEdge edge) :=
  Finset.univ.filter (fun f ↦ f.val ∈ s)

@[simp] theorem mem_remainingActive (s : Finset E) (f : RemainingEdge edge) :
    f ∈ remainingActive edge s ↔ f.val ∈ s := by
  simp [remainingActive]

local notation "D₀" => Dart (RemainingEdge edge)
local notation "D₁" => RemainingDart edge
local notation "I₀" => sphereProductModel D₀
local notation "I₁" => sphereProductModel D₁

/-- The entire untouched sphere product, including its poles and empty products. -/
def remainingCoordinateDiffeomorph :
    (D₀ → UnitSphere) ≃ₘ⟮I₀, I₁⟯ (D₁ → UnitSphere) where
  toFun x d := x ((remainingDartEquiv edge).symm d)
  invFun x d := x (remainingDartEquiv edge d)
  left_inv x := funext fun d ↦ congrArg x ((remainingDartEquiv edge).symm_apply_apply d)
  right_inv x := funext fun d ↦ congrArg x ((remainingDartEquiv edge).apply_symm_apply d)
  contMDiff_toFun := contMDiff_pi_iff.mpr fun _ ↦ contMDiff_apply
  contMDiff_invFun := contMDiff_pi_iff.mpr fun _ ↦ contMDiff_apply

@[simp] theorem remainingCoordinateDiffeomorph_apply
    (x : D₀ → UnitSphere) (d : D₁) :
    remainingCoordinateDiffeomorph edge x d = x ((remainingDartEquiv edge).symm d) := rfl

/-- The native derivative reads exactly the same original tangent coordinates. -/
theorem remainingCoordinateDiffeomorph_derivative
    (x : D₀ → UnitSphere) (v : TangentSpace I₀ x) :
    mfderiv I₀ I₁ (remainingCoordinateDiffeomorph edge) x v =
      fun d ↦ v ((remainingDartEquiv edge).symm d) := by
  exact DFunLike.congr_fun
    (TauCeti.mfderiv_precomp (I := fun _ : D₀ ↦ 𝓡 2)
      (M := fun _ : D₀ ↦ UnitSphere) (remainingDartEquiv edge).symm x) v

/-- There is no change in scale, sign or sphere-area normalization. -/
theorem remainingCoordinateDiffeomorph_mpullback :
    SmoothForm.mpullback (remainingCoordinateDiffeomorph edge)
      (remainingCoordinateDiffeomorph edge).contMDiff (sphereProductForm D₁) =
        sphereProductForm D₀ := by
  apply SmoothBundleForm.ext_eval₂
  intro x v w
  rw [SmoothForm.eval₂_mpullback, sphereProductForm_eval,
    remainingCoordinateDiffeomorph_derivative, remainingCoordinateDiffeomorph_derivative,
    sphereProductForm_eval]
  exact Equiv.sum_comp (remainingDartEquiv edge).symm
    (fun d ↦ sphereAreaForm.eval₂ (x d) (v d) (w d))

/-- The original stage equations in the two equivalent untouched-dart indices. -/
theorem remainingCoordinateDiffeomorph_mem (s : Finset E) (x : D₀ → UnitSphere) :
    remainingCoordinateDiffeomorph edge x ∈ remainingStage edge s ↔
      x ∈ edgeStage (remainingActive edge s) := by
  constructor
  · intro h f
    have hf := h f.val f.property
    by_cases hs : f.val ∈ s
    · rw [ite_eq_left ((mem_remainingActive edge s f).mpr hs)]
      rw [ite_eq_left hs] at hf
      exact hf
    · rw [ite_eq_right (fun hmem ↦ hs ((mem_remainingActive edge s f).mp hmem))]
      rw [ite_eq_right hs] at hf
      exact hf
  · intro h f hf
    have hh := h (⟨f, hf⟩ : RemainingEdge edge)
    by_cases hs : f ∈ s
    · rw [ite_eq_left hs]
      rw [ite_eq_left ((mem_remainingActive edge s ⟨f, hf⟩).mpr hs)] at hh
      exact hh
    · rw [ite_eq_right hs]
      rw [ite_eq_right (fun hmem ↦ hs ((mem_remainingActive edge s ⟨f, hf⟩).mp hmem))] at hh
      exact hh

/-- The literal original remaining-stage parametrization. -/
def remainingParam (s : Finset E) :
    NativeStageCarrier (remainingActive edge s) → (D₁ → UnitSphere) :=
  remainingCoordinateDiffeomorph edge ∘ nativeStageParam (remainingActive edge s)

theorem remainingParam_smooth (s : Finset E) :
    ContMDiff (nativeStageModel (remainingActive edge s)) I₁ ∞ (remainingParam edge s) :=
  (remainingCoordinateDiffeomorph edge).contMDiff.comp
    (contMDiff_nativeStageParam (remainingActive edge s))

/-- This construction covers every original point, rather than a local chart. -/
theorem remainingParam_range (s : Finset E) :
    range (remainingParam edge s) = remainingStage edge s := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    apply (remainingCoordinateDiffeomorph_mem edge s _).mpr
    rw [← range_nativeStageParam]
    exact mem_range_self _
  · intro hx
    have hpre : (remainingCoordinateDiffeomorph edge).symm x ∈
        edgeStage (remainingActive edge s) := by
      apply (remainingCoordinateDiffeomorph_mem edge s _).mp
      simpa only [Diffeomorph.apply_symm_apply] using hx
    rw [← range_nativeStageParam] at hpre
    obtain ⟨p, hp⟩ := hpre
    exact ⟨p, by
      change remainingCoordinateDiffeomorph edge
        (nativeStageParam (remainingActive edge s) p) = x
      rw [hp, Diffeomorph.apply_symm_apply]⟩

theorem remainingParam_isSmoothEmbedding (s : Finset E) :
    Manifold.IsSmoothEmbedding (nativeStageModel (remainingActive edge s)) I₁ ∞
      (remainingParam edge s) :=
  (remainingCoordinateDiffeomorph edge).isSmoothEmbedding_comp (by simp)
    (nativeStageParam_isLagrangianEmbedding (remainingActive edge s)).isSmoothEmbedding

/-- The unchanged product brane is Lagrangian for the actual remaining form. -/
theorem remainingParam_isLagrangian (s : Finset E) :
    (sphereProductForm_isSymplectic D₁).isNondegenerate.IsLagrangianEmbedding
      (nativeStageModel (remainingActive edge s)) (remainingParam edge s) := by
  apply (SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_iff_of_isSmoothEmbedding
    (remainingParam_isSmoothEmbedding edge s)).mpr
  exact (SmoothTwoForm.IsNondegenerate.isLagrangianMap_diffeomorph_comp_iff
    (hσ₂ := (sphereProductForm_isSymplectic D₁).isNondegenerate)
    (remainingCoordinateDiffeomorph edge) (remainingCoordinateDiffeomorph_mpullback edge)).mpr
    (nativeStageParam_isLagrangianEmbedding (remainingActive edge s)).isLagrangianMap

/-- The actual smooth compact factor supplied to the full trace product. -/
def remainingEmbedding (s : Finset E) :
    SmoothEmbedding (nativeStageModel (remainingActive edge s)) I₁ ∞
      (NativeStageCarrier (remainingActive edge s)) (D₁ → UnitSphere) :=
  SmoothEmbedding.ofIsSmoothEmbedding _ (remainingParam_isSmoothEmbedding edge s)

@[simp] theorem remainingEmbedding_apply (s : Finset E)
    (p : NativeStageCarrier (remainingActive edge s)) :
    remainingEmbedding edge s p = remainingParam edge s p :=
  SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ _

/-- Compactness is derived from the finite original sphere/circle product. -/
theorem remainingStage_isCompact (s : Finset E) : IsCompact (remainingStage edge s) := by
  rw [← remainingParam_range edge s]
  exact isCompact_range (remainingParam_smooth edge s).continuous

theorem remainingEmbedding_range_isClosed (s : Finset E) :
    IsClosed (range (remainingEmbedding edge s)) :=
  (isCompact_range (remainingEmbedding edge s).contMDiff.continuous).isClosed

/-- Even the empty remaining product contributes its unique point. -/
theorem remainingEmbedding_range_nonempty (s : Finset E) :
    (range (remainingEmbedding edge s)).Nonempty := by
  let p : NativeStageCarrier (remainingActive edge s) :=
    (fun _ ↦ equatorBraneParam 1, fun _ ↦ 1)
  exact ⟨remainingEmbedding edge s p, ⟨p, rfl⟩⟩

end JainFirst.Pairwise.CylindricalGraphBraneAttachment
