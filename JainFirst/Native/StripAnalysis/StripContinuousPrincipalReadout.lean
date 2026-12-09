module

public import TauCeti.Topology.VectorBundle.Hom
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Read an actual continuous endomorphism bundle in a continuous finite frame. -/

public noncomputable section

open Bundle Function
open scoped Bundle

namespace JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Conjugating an actual continuous bundle endomorphism by an actual continuous
finite frame gives a continuous operator-norm family. The inverse frame's
continuity is derived from the finite-rank bundle inverse theorem. -/
theorem continuous_stripPrincipal_in_frame
    {X B F G : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {E : B → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace G E)]
    [FiberBundle G E] [VectorBundle ℝ G E]
    [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousSMul ℝ (E b)]
    (f : C(X, B)) (e : ∀ x, F ≃L[ℝ] E (f x))
    (he : Continuous fun z : X × F ↦ (⟨f z.1, e z.1 z.2⟩ : TotalSpace G E))
    (J : ∀ x, E (f x) →L[ℝ] E (f x))
    (hJ : Continuous fun x ↦ TotalSpace.mk' (G →L[ℝ] G)
      (E := fun b ↦ E b →L[ℝ] E b) (f x) (J x)) :
    Continuous fun x ↦ (e x).symm.toContinuousLinearMap.comp
      ((J x).comp (e x).toContinuousLinearMap) := by
  let : ∀ x, AddCommGroup (((f : X → B) *ᵖ E) x) := fun x ↦ inferInstanceAs (AddCommGroup (E (f x)))
  let : ∀ x, Module ℝ (((f : X → B) *ᵖ E) x) := fun x ↦ inferInstanceAs (Module ℝ (E (f x)))
  let : ∀ x, TopologicalSpace (((f : X → B) *ᵖ E) x) := fun x ↦ inferInstanceAs (TopologicalSpace (E (f x)))
  have heP : Continuous (fun p : TotalSpace F (Bundle.Trivial X F) ↦
      (⟨p.proj, e p.proj p.2⟩ : TotalSpace G ((f : X → B) *ᵖ E))) := by
    rw [(inducing_pullbackTotalSpaceEmbedding G E f).continuous_iff]
    exact ((Bundle.Trivial.homeomorphProd X F).continuous.fst).prodMk
      (he.comp (Bundle.Trivial.homeomorphProd X F).continuous)
  have hi := TauCeti.continuous_bundle_symm
    (E₁ := Bundle.Trivial X F) (E₂ := ((f : X → B) *ᵖ E)) (F₁ := F) (F₂ := G) e heP
  have hJE : Continuous (fun z : X × F ↦
      (⟨f z.1, J z.1 (e z.1 z.2)⟩ : TotalSpace G E)) :=
    (hJ.comp continuous_fst).clm_bundle_apply he
  have hJEP : Continuous (fun z : X × F ↦
      (⟨z.1, J z.1 (e z.1 z.2)⟩ : TotalSpace G ((f : X → B) *ᵖ E))) := by
    rw [(inducing_pullbackTotalSpaceEmbedding G E f).continuous_iff]
    exact continuous_fst.prodMk hJE
  have hJoint : Continuous (fun z : X × F ↦ (e z.1).symm (J z.1 (e z.1 z.2))) :=
    ((Bundle.Trivial.homeomorphProd X F).continuous.comp (hi.comp hJEP)).snd
  apply continuous_clm_apply.2
  intro v
  exact hJoint.comp (continuous_id.prodMk continuous_const)

end JainFirst.Native.StripAnalysis
