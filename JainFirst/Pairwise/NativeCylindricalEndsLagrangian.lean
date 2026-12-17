module

public import JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
public import TauCeti.Geometry.Symplectic.Hamiltonian.CommutingFlow
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
import all TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import all JainFirst.Pairwise.SphereEndHamiltonianFlows
import all JainFirst.Pairwise.NativeCylindricalTraceSphereEnds
import all JainFirst.Pairwise.StageBraneGeometry
import all TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# The actual outgoing end as a compact Lagrangian embedding

The existing rotation and shear Hamiltonian flows preserve the actual native
edge form. Their selected composite lifts to exactly the selected two dart
coordinates and preserves the original whole sphere-product form. Actual
injectivity, nondegeneracy and the original compact stage source give a
smooth embedding; isotropy and the unchanged half dimension give the genuine
Lagrangian embedding of the literal full outgoing support, including poles.
No desired Lagrangian or form-preservation certificate is supplied.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.GraphTrace

local notation "N" => (UnitSphere × UnitSphere)
local notation "I₂" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "σedge" => (SmoothTwoForm.prod sphereAreaForm sphereAreaForm)

/-- The literal native Hamiltonian flow preserves the actual product form.
Completeness is derived from compactness, not supplied to this theorem. -/
theorem edgeHamiltonianFlow_mpullback {H : N → ℝ}
    (hH : ContMDiff I₂ 𝓘(ℝ) ∞ H) (t : ℝ) :
    TauCeti.mpullback I₂ I₂ (edgeHamiltonianFlow H t) σedge.1 = σedge.1 := by
  have hσ := isSymplectic_sphereAreaForm.prod isSymplectic_sphereAreaForm
  have hX : (σedge).IsHamiltonianVectorField H (edgeHamiltonianField H) :=
    (hσ).isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField H
  funext x
  change TauCeti.mpullback I₂ I₂ (flowOf (edgeHamiltonianField H) t) σedge.1 x = σedge.1 x
  exact hX.mpullback_flowOf_apply hσ.isClosed (hH.of_le (by simp))
    ((contMDiff_edgeHamiltonianField hH).of_le (by simp))
    ((isComplete_edgeHamiltonianField hH).mem_flowDomain t x)

/-- Form preservation belongs to the EXISTING actual time diffeomorphism. -/
theorem edgeHamiltonianTimeDiffeomorph_mpullback {H : N → ℝ}
    (hH : ContMDiff I₂ 𝓘(ℝ) ∞ H) (t : ℝ) :
    SmoothForm.mpullback (edgeHamiltonianTimeDiffeomorph H hH t)
      (edgeHamiltonianTimeDiffeomorph H hH t).contMDiff σedge = σedge := by
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback]
  exact edgeHamiltonianFlow_mpullback hH t

/-- The exact smooth composite already underlying nativeSphereEndHomeomorph;
there is no new sphere-end choice. -/
def nativeSphereEndDiffeomorph {R : ℝ} (Q : SphereEndShearData R) :
    N ≃ₘ^∞⟮I₂,I₂⟯ N :=
  (edgeHamiltonianTimeDiffeomorph (nativeSphereEndRotationHamiltonian Q)
    (contMDiff_nativeSphereEndRotationHamiltonian Q) 1).trans
    (edgeHamiltonianTimeDiffeomorph
      (nativeSphereEndShearHamiltonian Q.angularParameter Q.scale)
      (contMDiff_nativeSphereEndShearHamiltonian Q.parameter_gt_one Q.scale) (-1))

/-- The actual map is the same one used by the outgoing-support identity. -/
theorem nativeSphereEndDiffeomorph_eq_actual {R : ℝ} (Q : SphereEndShearData R) :
    (nativeSphereEndDiffeomorph Q : N → N) = (nativeSphereEndHomeomorph Q : N → N) := by
  funext p
  exact (nativeSphereEndHomeomorph_apply Q p).symm

/-- The actual rotation(1), then shear(-1), composite preserves the same form. -/
theorem nativeSphereEndDiffeomorph_mpullback {R : ℝ} (Q : SphereEndShearData R) :
    SmoothForm.mpullback (nativeSphereEndDiffeomorph Q)
      (nativeSphereEndDiffeomorph Q).contMDiff σedge = σedge := by
  let r := edgeHamiltonianTimeDiffeomorph (nativeSphereEndRotationHamiltonian Q)
    (contMDiff_nativeSphereEndRotationHamiltonian Q) 1
  let s := edgeHamiltonianTimeDiffeomorph
    (nativeSphereEndShearHamiltonian Q.angularParameter Q.scale)
    (contMDiff_nativeSphereEndShearHamiltonian Q.parameter_gt_one Q.scale) (-1)
  have hr : SmoothForm.mpullback r r.contMDiff σedge = σedge :=
    edgeHamiltonianTimeDiffeomorph_mpullback (contMDiff_nativeSphereEndRotationHamiltonian Q) 1
  have hs : SmoothForm.mpullback s s.contMDiff σedge = σedge :=
    edgeHamiltonianTimeDiffeomorph_mpullback
      (contMDiff_nativeSphereEndShearHamiltonian Q.parameter_gt_one Q.scale) (-1)
  change SmoothForm.mpullback (s ∘ r) (s.contMDiff.comp r.contMDiff) σedge = σedge
  rw [← SmoothForm.mpullback_mpullback r s r.contMDiff s.contMDiff σedge,hs,hr]

end JainFirst.Pairwise.GraphTrace

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 125000

variable {E : Type} [Fintype E] [DecidableEq E]

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "I₂" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "σedge" => (SmoothTwoForm.prod sphereAreaForm sphereAreaForm)

/-- Read the original two sphere coordinates of one actual edge. -/
def nativeEndPairRead (e : E) (x : D → UnitSphere) : UnitSphere × UnitSphere :=
  (x (e,false),x (e,true))

omit [DecidableEq E] in
theorem contMDiff_nativeEndPairRead (e : E) :
    ContMDiff Iₛ I₂ ∞ (nativeEndPairRead e) :=
  contMDiff_apply.prodMk contMDiff_apply

omit [DecidableEq E] in
theorem mfderiv_nativeEndPairRead (e : E) (p : D → UnitSphere)
    (v : TangentSpace Iₛ p) :
    mfderiv Iₛ I₂ (nativeEndPairRead e) p v = (v (e,false),v (e,true)) := by
  have h := ((TauCeti.hasMFDerivAt_apply (I := fun _ : D ↦ 𝓡 2) (e,false) p).prodMk
    (TauCeti.hasMFDerivAt_apply (I := fun _ : D ↦ 𝓡 2) (e,true) p)).mfderiv
  exact DFunLike.congr_fun h v

omit [DecidableEq E] in
/-- The pullback from a two-sphere edge is exactly its two original summands. -/
theorem nativeEndPairRead_mpullback (e : E) :
    SmoothForm.mpullback (nativeEndPairRead e) (contMDiff_nativeEndPairRead e) σedge =
      ∑ b : Bool, SmoothForm.mpullback (fun x : D → UnitSphere ↦ x (e,b))
        contMDiff_apply sphereAreaForm := by
  apply SmoothBundleForm.ext_eval₂
  intro p v w
  rw [Fintype.sum_bool,SmoothBundleForm.eval₂_add,SmoothForm.eval₂_mpullback,
    SmoothTwoForm.eval₂_prod,mfderiv_nativeEndPairRead,mfderiv_nativeEndPairRead,
    SmoothForm.eval₂_mpullback,SmoothForm.eval₂_mpullback,
    TauCeti.mfderiv_apply,TauCeti.mfderiv_apply]
  change
    SmoothBundleForm.eval₂ sphereAreaForm (p (e,false)) (v (e,false)) (w (e,false)) +
        SmoothBundleForm.eval₂ sphereAreaForm (p (e,true)) (v (e,true)) (w (e,true)) =
      SmoothBundleForm.eval₂ sphereAreaForm (p (e,true)) (v (e,true)) (w (e,true)) +
        SmoothBundleForm.eval₂ sphereAreaForm (p (e,false)) (v (e,false)) (w (e,false))
  exact add_comm _ _

omit [DecidableEq E] in
/-- Regroup the existing native form by actual edges without changing it. -/
theorem sphereProductForm_eq_nativeEndPairs :
    σ = ∑ e : E, SmoothForm.mpullback (nativeEndPairRead e)
      (contMDiff_nativeEndPairRead e) σedge := by
  unfold sphereProductForm
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  exact (nativeEndPairRead_mpullback e).symm

/-- The actual selected native sphere-end function preserves the edge form. -/
theorem nativeActualSphereEnd_mpullback {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    SmoothForm.mpullback (nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall))
      (contMDiff_nativeTraceSphereEndHomeomorph hR hsmall) σedge = σedge := by
  let Q := nativeTraceSphereEndData hR hsmall
  have h := nativeSphereEndDiffeomorph_mpullback Q
  have he := nativeSphereEndDiffeomorph_eq_actual Q
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  simp only [SmoothForm.coe_mpullback] at h' ⊢
  rw [he] at h'
  exact h'

/-- The SAME actual selected-edge map preserves the original whole product form. -/
theorem nativeTraceEdgeEndMap_mpullback {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) :
    SmoothForm.mpullback (nativeTraceEdgeEndMap hR hsmall e)
      (contMDiff_nativeTraceEdgeEndMap hR hsmall e) σ = σ := by
  let F := nativeTraceEdgeEndMap hR hsmall e
  let Φ := nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)
  have hF := contMDiff_nativeTraceEdgeEndMap hR hsmall e
  have hΦ := contMDiff_nativeTraceSphereEndHomeomorph hR hsmall
  calc
    SmoothForm.mpullback F hF σ =
        SmoothForm.mpullback F hF (∑ f : E, SmoothForm.mpullback
          (nativeEndPairRead f) (contMDiff_nativeEndPairRead f) σedge) :=
      congrArg (fun α : SmoothTwoForm Iₛ (D → UnitSphere) ↦ SmoothForm.mpullback F hF α)
        (sphereProductForm_eq_nativeEndPairs (E := E))
    _ = ∑ f : E, SmoothForm.mpullback F hF (SmoothForm.mpullback
        (nativeEndPairRead f) (contMDiff_nativeEndPairRead f) σedge) := by
      rw [map_sum]
    _ = ∑ f : E, SmoothForm.mpullback
        (nativeEndPairRead f) (contMDiff_nativeEndPairRead f) σedge := by
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : f = e
      · subst f
        have he : nativeEndPairRead e ∘ F = Φ ∘ nativeEndPairRead e := by
          funext x
          exact nativeTraceEdgeEndMap_at_edge hR hsmall e x
        rw [SmoothForm.mpullback_mpullback_of_comp_eq
          hF (contMDiff_nativeEndPairRead e) (contMDiff_nativeEndPairRead e) hΦ he σedge,
          nativeActualSphereEnd_mpullback hR hsmall]
      · have he : nativeEndPairRead f ∘ F = nativeEndPairRead f := by
          funext x
          exact Prod.ext (nativeTraceEdgeEndMap_away hR hsmall e x (f,false) hf)
            (nativeTraceEdgeEndMap_away hR hsmall e x (f,true) hf)
        rw [SmoothForm.mpullback_mpullback F (nativeEndPairRead f)
          hF (contMDiff_nativeEndPairRead f) σedge]
        apply Subtype.ext
        simp only [SmoothForm.coe_mpullback, he]
    _ = σ := (sphereProductForm_eq_nativeEndPairs (E := E)).symm

omit [Fintype E] in
/-- Injectivity uses the actual local homeomorphism only; no global inverse
smoothness package or new sphere-end choice is needed. -/
theorem nativeTraceEdgeEndMap_injective {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) :
    Injective (nativeTraceEdgeEndMap hR hsmall e) := by
  intro x y h
  have he := congrArg (nativeEndPairRead e) h
  change (nativeTraceEdgeEndMap hR hsmall e x (e,false),
    nativeTraceEdgeEndMap hR hsmall e x (e,true)) =
    (nativeTraceEdgeEndMap hR hsmall e y (e,false),
      nativeTraceEdgeEndMap hR hsmall e y (e,true)) at he
  rw [nativeTraceEdgeEndMap_at_edge,nativeTraceEdgeEndMap_at_edge] at he
  have hp := (nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)).injective he
  funext d
  rcases d with ⟨f,b⟩
  by_cases hf : f = e
  · subst f
    cases b
    · exact congrArg Prod.fst hp
    · exact congrArg Prod.snd hp
  · have hd := congrFun h (f,b)
    rw [nativeTraceEdgeEndMap_away hR hsmall e x (f,b) hf,
      nativeTraceEdgeEndMap_away hR hsmall e y (f,b) hf] at hd
    exact hd

/-- Actual form preservation and native nondegeneracy force the actual
ambient derivative to be injective. -/
theorem nativeTraceEdgeEndMap_injective_mfderiv {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (p : D → UnitSphere) :
    Injective (mfderiv Iₛ Iₛ (nativeTraceEdgeEndMap hR hsmall e) p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply (SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp (hσ).isNondegenerate) p v
  intro w
  have h := congrArg (fun α : SmoothTwoForm Iₛ (D → UnitSphere) ↦ α.eval₂ p v w)
    (nativeTraceEdgeEndMap_mpullback hR hsmall e)
  rw [SmoothForm.eval₂_mpullback,hv,SmoothBundleForm.eval₂_zero_left] at h
  exact h.symm

/-- Every actual enlarged-family parametrization is a genuine Lagrangian
embedding. Form preservation and compact-domain embedding are derived. -/
theorem nativeTraceEndStageParam_isLagrangianEmbedding {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (i : Finset E × Bool) :
    (hσ).isNondegenerate.IsLagrangianEmbedding (nativeStageModel i.1)
      (nativeTraceEndStageParam hR hsmall e i) := by
  rcases i with ⟨stage,b⟩
  cases b
  · exact nativeStageParam_isLagrangianEmbedding stage
  · let F := nativeTraceEdgeEndMap hR hsmall e
    let j := nativeStageParam stage
    have hF := contMDiff_nativeTraceEdgeEndMap hR hsmall e
    have hj := contMDiff_nativeStageParam stage
    have hOut : ContMDiff (nativeStageModel stage) Iₛ ∞ (F ∘ j) := hF.comp hj
    have hIso : (hσ).isNondegenerate.IsIsotropicMap (nativeStageModel stage) (F ∘ j) := by
      apply (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero hOut).mpr
      rw [← SmoothForm.mpullback_mpullback j F hj hF σ,
        nativeTraceEdgeEndMap_mpullback hR hsmall e]
      exact (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero hj).mp
        (nativeStageParam_isLagrangianEmbedding stage).isLagrangianMap.isIsotropicMap
    have hInj : Injective (F ∘ j) :=
      (nativeTraceEdgeEndMap_injective hR hsmall e).comp (injective_nativeStageParam stage)
    have hDer : ∀ p : NativeStageCarrier stage,
        Injective (mfderiv (nativeStageModel stage) Iₛ (F ∘ j) p) := by
      intro p v w h
      apply (nativeStageParam_isLagrangianEmbedding stage).isImmersion.mfderiv_injective (by simp) p
      apply nativeTraceEdgeEndMap_injective_mfderiv hR hsmall e (j p)
      have hv := mfderiv_comp_apply p (hF.mdifferentiableAt (by simp))
        (hj.mdifferentiableAt (by simp)) v
      have hw := mfderiv_comp_apply p (hF.mdifferentiableAt (by simp))
        (hj.mdifferentiableAt (by simp)) w
      exact hv.symm.trans (h.trans hw)
    have hEmb : Manifold.IsSmoothEmbedding (nativeStageModel stage) Iₛ ∞ (F ∘ j) :=
      ⟨hOut.isImmersion_of_injective_mfderiv (by simp) hDer,
        (hOut.continuous.isClosedEmbedding hInj).isEmbedding⟩
    exact hIso.isLagrangianEmbedding_of_finrank hEmb (nativeStage_half_dimension stage)

/-- The original compact source and model are retained; only the embedding
is replaced by the literal actual enlarged-family map. -/
@[expose]
def nativeTraceEndStageBrane {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (e : E) (i : Finset E × Bool) : BraneData Iₛ (D → UnitSphere) :=
  { nativeStageBrane i.1 with embedding := nativeTraceEndStageParam hR hsmall e i }

theorem nativeTraceEndStageBrane_support {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (i : Finset E × Bool) :
    (nativeTraceEndStageBrane hR hsmall e i).support =
      range (nativeTraceEndStageParam hR hsmall e i) := rfl

theorem nativeTraceEndStageBrane_valid {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (i : Finset E × Bool) :
    (nativeTraceEndStageBrane hR hsmall e i).Valid (hσ).isNondegenerate := by
  refine ⟨?_,nativeTraceEndStageParam_isLagrangianEmbedding hR hsmall e i,?_⟩
  · change IsManifold (nativeStageModel i.1) ∞ (NativeStageCarrier i.1)
    infer_instance
  · change IsCompact (range (nativeTraceEndStageParam hR hsmall e i))
    exact isCompact_range (contMDiff_nativeTraceEndStageParam hR hsmall e i).continuous

/-- The genuine compact Lagrangian embedding parametrizes the entire
literal outgoing sphere, including poles, and the original rest factors. -/
theorem nativeTraceEndStageBrane_outgoing_support {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (stage : Finset E) :
    (nativeTraceEndStageBrane hR hsmall e (insert e stage,true)).support =
      nativeTraceOutgoingStage R stage e :=
  range_nativeTraceEndStageParam_outgoing hR hsmall e stage

end JainFirst.Pairwise
