module

public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructureFamily
import all TauCeti.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Ambient representatives and the actual native tangent endomorphisms. -/

public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

variable {E H M A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

local notation "Iₐ" => 𝓘(ℝ, A)
local notation "Time" => (ℝ × M)
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I

variable (i : M → A) (normalize : A → M)

/-- Push forward a genuine target-time tangent map and precompose with the
derivative of normalization. -/
def spatialAmbientEndomorphism
    (B : ∀ q : Time, TangentSpace I q.2 →L[ℝ] TangentSpace I q.2)
    (p : ℝ × A) : A →L[ℝ] A :=
  (mfderiv I Iₐ i (normalize p.2)).comp
    ((B (p.1, normalize p.2)).comp (mfderiv Iₐ I normalize p.2))

/-- Read an ambient endomorphism in the actual tangent fibre. -/
def spatialRestrictEndomorphism (x : M) (B : A →L[ℝ] A) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (mfderiv Iₐ I normalize (i x)).comp (B.comp (mfderiv I Iₐ i x))

/-- The same restriction as a continuous linear map in the ambient endomorphism. -/
def spatialRestrictEndomorphismCLM (x : M) : (A →L[ℝ] A) →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E A E (mfderiv Iₐ I normalize (i x))).comp
    (ContinuousLinearMap.flip (ContinuousLinearMap.compL ℝ E A A) (mfderiv I Iₐ i x))

omit [IsManifold I ∞ M] [FiniteDimensional ℝ A] in
theorem spatialRestrictEndomorphismCLM_apply (x : M) (B : A →L[ℝ] A) :
    spatialRestrictEndomorphismCLM (I := I) i normalize x B =
      spatialRestrictEndomorphism (I := I) i normalize x B := by
  unfold spatialRestrictEndomorphismCLM spatialRestrictEndomorphism
  rfl

variable {U : Set A} (hU : IsOpen U) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
  (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U)

include hU hi hN in
theorem contDiffOn_spatialAmbientEndomorphism
    (B : ∀ q : Time, TangentSpace I q.2 →L[ℝ] TangentSpace I q.2)
    (hB : ContMDiff Iₜ (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Time ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2 (B q))) :
    ContDiffOn ℝ ∞ (spatialAmbientEndomorphism i normalize B) (univ ×ˢ U) := by
  let S : Set (ℝ × A) := univ ×ˢ U
  apply contDiffOn_clm_apply.2
  intro w
  let v (y : A) : TangentBundle Iₐ A := ⟨y, w⟩
  have hv : ContMDiff Iₐ (Iₐ).tangent ∞ v :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const Iₐ w ∞
  have hNw : ContMDiffOn Iₐ I.tangent ∞
      (fun y : A ↦ (⟨normalize y, mfderiv Iₐ I normalize y w⟩ : TangentBundle I M)) U := by
    have hd := (hN.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn).comp
      hv.contMDiffOn (fun _ hy ↦ hy)
    refine hd.congr fun y hy ↦ ?_
    change (⟨normalize y, mfderiv Iₐ I normalize y w⟩ : TangentBundle I M) =
      ⟨normalize y, mfderivWithin Iₐ I normalize U y w⟩
    rw [mfderivWithin_of_isOpen hU hy]
  have hp : MapsTo (Prod.snd : ℝ × A → A) S U := fun _ hs ↦ hs.2
  have hproj : ContMDiffOn 𝓘(ℝ, ℝ × A) Iₐ ∞ (Prod.snd : ℝ × A → A) S :=
    contDiff_snd.contDiffOn.contMDiffOn
  have ht : ContMDiffOn 𝓘(ℝ, ℝ × A) 𝓘(ℝ) ∞ (Prod.fst : ℝ × A → ℝ) S :=
    contDiff_fst.contDiffOn.contMDiffOn
  have hx : ContMDiffOn 𝓘(ℝ, ℝ × A) I ∞ (fun q : ℝ × A ↦ normalize q.2) S :=
    hN.comp hproj hp
  have hV := hNw.comp hproj hp
  have hW := (hB.comp_contMDiffOn (ht.prodMk hx)).clm_bundle_apply hV
  have hOut := (hi.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp_contMDiffOn hW
  refine hOut.contDiffOn.congr fun q _ ↦ ?_
  exact (mvfderiv_apply_eq_mfderiv_apply i (normalize q.2)
    (B (q.1, normalize q.2) (mfderiv Iₐ I normalize q.2 w))).symm

variable (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ A] in
include hU hi hN hdom hleft in
/-- Restriction after extension really is the original native endomorphism. -/
theorem spatialRestrictEndomorphism_spatialAmbientEndomorphism
    (B : ∀ q : Time, TangentSpace I q.2 →L[ℝ] TangentSpace I q.2) (t : ℝ) (x : M) :
    spatialRestrictEndomorphism i normalize x (spatialAmbientEndomorphism i normalize B (t, i x)) =
      B (t, x) := by
  have hx := hdom (mem_univ x)
  have hD : mfderiv I I (normalize ∘ i) x =
      (mfderiv Iₐ I normalize (i x)).comp (mfderiv I Iₐ i x) := mfderiv_comp x
    (((hN _ hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    (hi.mdifferentiableAt (x := x) (by simp))
  rw [show normalize ∘ i = id from funext hleft, mfderiv_id] at hD
  have h₁ : (mfderiv Iₐ I normalize (i x)).comp (mfderiv I Iₐ i x) =
      ContinuousLinearMap.id ℝ E := hD.symm
  let di (y : M) : E →L[ℝ] A := mfderiv I Iₐ i y
  let dn : A →L[ℝ] E := mfderiv Iₐ I normalize (i x)
  let b (y : M) : E →L[ℝ] E := B (t, y)
  change dn.comp (((di (normalize (i x))).comp ((b (normalize (i x))).comp dn)).comp (di x)) = b x
  have hdn : dn.comp (di x) = ContinuousLinearMap.id ℝ E := h₁
  rw [hleft x]
  simp only [ContinuousLinearMap.comp_assoc, hdn, ContinuousLinearMap.comp_id]
  rw [← ContinuousLinearMap.comp_assoc dn, hdn, ContinuousLinearMap.id_comp]

variable {K HK N : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [TopologicalSpace HK] {IN : ModelWithCorners ℝ K HK}
  [TopologicalSpace N] [ChartedSpace HK N] [IsManifold IN ∞ N]

omit [FiniteDimensional ℝ A] [IsManifold IN ∞ N] in
include hU hi hN hdom hleft in
/-- The family stays smooth after tangent restriction of ambient coefficients,
also when the joint domain includes an infinite-dimensional parameter. -/
theorem contMDiff_spatialRestrictEndomorphism_along {x : N → M}
    (hx : ContMDiff IN I ∞ x) {B : N → A →L[ℝ] A}
    (hB : ContMDiff IN 𝓘(ℝ, A →L[ℝ] A) ∞ B) :
    ContMDiff IN (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : N ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) (x q)
        (spatialRestrictEndomorphism i normalize (x q) (B q))) := by
  intro q₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨hx.contMDiffAt, ?_⟩
  let x₀ := x q₀
  have hi₀ := (hi x₀).mfderiv_const (m := ∞) (by simp)
  have hmem : i x₀ ∈ U := hdom (mem_univ x₀)
  have hN₀ := ((hN _ hmem).contMDiffAt (hU.mem_nhds hmem)).mfderiv_const (m := ∞) (by simp)
  have hDi := hi₀.comp q₀ hx.contMDiffAt
  have hDN := hN₀.comp q₀ (hi.comp hx).contMDiffAt
  convert hDN.clm_comp (hB.contMDiffAt.clm_comp hDi) using 1
  funext q
  simp only [inTangentCoordinates, Function.comp_apply, id_eq, spatialRestrictEndomorphism,
    ContinuousLinearMap.inCoordinates, TangentBundle.continuousLinearMapAt_model_space,
    TangentBundle.symmL_model_space, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.comp_assoc]
  ext v
  let r (y : M) : E →L[ℝ] E :=
    (trivializationAt E (TangentSpace I) (x q₀)).continuousLinearMapAt ℝ y
  let d : A →L[ℝ] E := mfderiv Iₐ I normalize (i (x q))
  let w : A := mfderiv I Iₐ i (x q)
    ((trivializationAt E (TangentSpace I) (x q₀)).symmL ℝ (x q) v)
  rw [hleft x₀]
  change r (x q) (d (B q w)) = r (normalize (i (x q))) (d (B q ((ContinuousLinearMap.id ℝ A) w)))
  rw [hleft (x q), ContinuousLinearMap.id_apply]

end JainFirst.Floer.V4
