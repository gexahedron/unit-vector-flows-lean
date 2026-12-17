module

public import JainFirst.DeterminantSquareDisk
import TauCeti.Topology.VectorBundle.Contractible
import all JainFirst.DeterminantSquareBundle

/-!
# Squared determinant frames induced by ambient frames

A continuous complex frame of a vector bundle induces a nowhere-zero frame of
its squared determinant line. Reading a tangent determinant section in this
frame gives the Maslov phase of the actual boundary planes expressed in the
ambient frame. Thus the coordinate-ray hypothesis in the disc winding formula
follows from an equality of boundary planes.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Set TauCeti
open scoped unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

variable {B X F ι : Type} [TopologicalSpace B] [TopologicalSpace X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (C : VectorBundleCore ℂ B F ι) (f : C(X, B))
  (φ : X → F ≃L[ℂ] F)

/-- The coordinate of the frame induced on the squared determinant line. -/
def squaredDeterminantFrameVector (x : X) : (squaredDeterminantCore C).Fiber (f x) :=
  LinearMap.det ((φ x).toLinearEquiv : F →ₗ[ℂ] F) ^ 2

omit [FiniteDimensional ℂ F] in
/-- An ambient frame induces a nonzero squared determinant vector at every point. -/
theorem squaredDeterminantFrameVector_ne_zero (x : X) :
    squaredDeterminantFrameVector C f φ x ≠ 0 :=
  pow_ne_zero _ (φ x).toLinearEquiv.isUnit_det'.ne_zero

/-- Continuity of the ambient frame implies continuity of its squared determinant
frame, including across changes of the preferred bundle chart. -/
theorem continuous_squaredDeterminantFrameVector
    (hφ : Continuous fun q : X × F ↦ (⟨f q.1, φ q.1 q.2⟩ : C.TotalSpace)) :
    Continuous fun x ↦ (⟨f x, squaredDeterminantFrameVector C f φ x⟩ :
      (squaredDeterminantCore C).TotalSpace) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  refine (FiberBundle.continuousAt_totalSpace ℂ _).2 ⟨f.continuous.continuousAt, ?_⟩
  let A (y : X) : F →L[ℂ] F :=
    (C.coordChange (C.indexAt (f y)) (C.indexAt (f x)) (f y)).comp (φ y : F →L[ℂ] F)
  have hA : ContinuousAt A x := by
    refine continuousAt_clm_apply.2 fun v ↦ ?_
    have hv : Continuous fun y ↦ (⟨f y, φ y v⟩ : C.TotalSpace) :=
      hφ.comp (continuous_id.prodMk continuous_const)
    exact ((FiberBundle.continuousAt_totalSpace F _).1 hv.continuousAt).2
  have hd := (ContinuousLinearMap.continuous_det.continuousAt.comp hA).pow 2
  convert hd using 1
  ext y
  change (C.coordChange (C.indexAt (f y)) (C.indexAt (f x)) (f y)).det ^ 2 *
      LinearMap.det ((φ y).toLinearEquiv : F →ₗ[ℂ] F) ^ 2 = (A y).det ^ 2
  dsimp only [A]
  rw [ContinuousLinearMap.det_comp, mul_pow]
  rfl

/-- The continuous nonzero line frame canonically induced by an ambient frame. -/
def squaredDeterminantFrame
    (hφ : Continuous fun q : X × F ↦ (⟨f q.1, φ q.1 q.2⟩ : C.TotalSpace)) :
    C(X, (squaredDeterminantCore C).TotalSpace) :=
  ⟨fun x ↦ ⟨f x, squaredDeterminantFrameVector C f φ x⟩,
    continuous_squaredDeterminantFrameVector C f φ hφ⟩

@[simp]
theorem squaredDeterminantFrame_proj
    (hφ : Continuous fun q : X × F ↦ (⟨f q.1, φ q.1 q.2⟩ : C.TotalSpace)) (x : X) :
    (squaredDeterminantFrame C f φ hφ x).proj = f x := rfl

@[simp]
theorem squaredDeterminantFrame_val
    (hφ : Continuous fun q : X × F ↦ (⟨f q.1, φ q.1 q.2⟩ : C.TotalSpace)) (x : X) :
    (squaredDeterminantFrame C f φ hφ x).2 =
      LinearMap.det ((φ x).toLinearEquiv : F →ₗ[ℂ] F) ^ 2 := rfl

/-- A complex vector bundle admits an ambient frame, and hence an induced
squared determinant frame, along any map from a contractible paracompact base. -/
theorem exists_squaredDeterminantFrame
    [R1Space X] [ParacompactSpace X] [ContractibleSpace X] :
    ∃ (φ : X → F ≃L[ℂ] F)
      (hφ : Continuous fun q : X × F ↦ (⟨f q.1, φ q.1 q.2⟩ : C.TotalSpace)),
      ∀ x, (squaredDeterminantFrame C f φ hφ x).2 ≠ 0 := by
  let : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  let : ∀ b, IsTopologicalAddGroup (C.Fiber b) :=
    VectorBundle.isTopologicalAddGroup ℂ F C.Fiber
  let : ∀ b, ContinuousSMul ℂ (C.Fiber b) :=
    VectorBundle.continuousSMul ℂ F C.Fiber
  obtain ⟨φ, hφ⟩ := exists_continuous_frame (𝕜 := ℂ) (F := F) (E := C.Fiber) f.continuous
  exact ⟨φ, hφ, squaredDeterminantFrameVector_ne_zero C f φ⟩

section Disk

local notation "D₂" => maslovDiskPair
local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {P : TopPair.{0}} {C : VectorBundleCore ℂ P.fst F ι}

/-- An actual section of the squared determinant line has the Maslov index of
its boundary tangent planes in any extending ambient frame. The only boundary
identification concerns the planes themselves; no phase or winding identity is
assumed. -/
theorem complexLineSectionWinding_disk_eq_maslovIndex_of_ambientFrame
    (s : P ⟶ thomPair ℂ (squaredDeterminantCore C).Fiber)
    (hproj : ∀ x, (TopPair.Hom.fst s x).proj = x)
    (L : P.snd → Submodule ℝ F) (hL : ∀ x, IsComplexRealForm (L x))
    {L₀ : Submodule ℝ F} (h₀ : IsComplexRealForm L₀)
    (hray : ∀ x : P.snd,
      (TopPair.Hom.fst s (P.map x)).2 ∈ determinantSquareRay h₀ (hL x))
    (u : D₂ ⟶ P) (φ : (D₂).fst → F ≃L[ℂ] F)
    (hφ : Continuous fun q : (D₂).fst × F ↦
      (⟨TopPair.Hom.fst u q.1, φ q.1 q.2⟩ : C.TotalSpace))
    (Λ : TotallyRealLoop F)
    (hplanes : ∀ t : I, let z := (D₂).map (maslovDiskBoundaryPoint t)
      (Λ t).map (((φ z).toLinearEquiv : F →ₗ[ℂ] F).restrictScalars ℝ) =
        L (TopPair.Hom.snd u (maslovDiskBoundaryPoint t))) :
    complexLineSectionWinding s
      (TopPair.singularHomologyMap u Zₘ 2 complexOrientedDiskClass) = Λ.maslovIndex := by
  let f := (TopPair.Hom.fst u).hom
  let v := squaredDeterminantFrame C f φ hφ
  have hv (z : (D₂).fst) : (v z).2 ≠ 0 :=
    squaredDeterminantFrameVector_ne_zero C f φ z
  have hp (z : (D₂).fst) : (TopPair.Hom.fst (u ≫ s) z).proj = (v z).proj :=
    hproj (TopPair.Hom.fst u z)
  have hphase (t : I) : let z := (D₂).map (maslovDiskBoundaryPoint t)
      @Div.div ℂ inferInstance (TopPair.Hom.fst (u ≫ s) z).2 (v z).2 ∈
        determinantSquareRay h₀ (Λ.isMaximalTotallyReal t) := by
    let b := TopPair.Hom.snd u (maslovDiskBoundaryPoint t)
    let z := (D₂).map (maslovDiskBoundaryPoint t)
    have hb : P.map b = TopPair.Hom.fst u z := TopPair.Hom.w_apply u _
    change @Div.div ℂ inferInstance (TopPair.Hom.fst s (TopPair.Hom.fst u z)).2
        (LinearMap.det ((φ z).toLinearEquiv : F →ₗ[ℂ] F) ^ 2) ∈ _
    rw [← hb]
    exact div_detSq_mem_determinantSquareRay h₀ (Λ.isMaximalTotallyReal t) (hL b)
      (φ z).toLinearEquiv (hplanes t) (hray b)
  exact (determinantSquareSection_diskCoordinates s u v hv hp Λ h₀ hphase).choose_spec.2.2

/-- The boundary Maslov index read from an extending ambient frame is
independent of that frame. Both sides are compared with the same actual
relative section class. -/
theorem maslovIndex_eq_of_ambientFrames
    (s : P ⟶ thomPair ℂ (squaredDeterminantCore C).Fiber)
    (hproj : ∀ x, (TopPair.Hom.fst s x).proj = x)
    (L : P.snd → Submodule ℝ F) (hL : ∀ x, IsComplexRealForm (L x))
    {L₀ : Submodule ℝ F} (h₀ : IsComplexRealForm L₀)
    (hray : ∀ x : P.snd,
      (TopPair.Hom.fst s (P.map x)).2 ∈ determinantSquareRay h₀ (hL x))
    (u : D₂ ⟶ P) (φ ψ : (D₂).fst → F ≃L[ℂ] F)
    (hφ : Continuous fun q : (D₂).fst × F ↦
      (⟨TopPair.Hom.fst u q.1, φ q.1 q.2⟩ : C.TotalSpace))
    (hψ : Continuous fun q : (D₂).fst × F ↦
      (⟨TopPair.Hom.fst u q.1, ψ q.1 q.2⟩ : C.TotalSpace))
    (Λ Γ : TotallyRealLoop F)
    (hΛ : ∀ t : I, let z := (D₂).map (maslovDiskBoundaryPoint t)
      (Λ t).map (((φ z).toLinearEquiv : F →ₗ[ℂ] F).restrictScalars ℝ) =
        L (TopPair.Hom.snd u (maslovDiskBoundaryPoint t)))
    (hΓ : ∀ t : I, let z := (D₂).map (maslovDiskBoundaryPoint t)
      (Γ t).map (((ψ z).toLinearEquiv : F →ₗ[ℂ] F).restrictScalars ℝ) =
        L (TopPair.Hom.snd u (maslovDiskBoundaryPoint t))) :
    Λ.maslovIndex = Γ.maslovIndex :=
  (complexLineSectionWinding_disk_eq_maslovIndex_of_ambientFrame s hproj L hL h₀ hray
    u φ hφ Λ hΛ).symm.trans
    (complexLineSectionWinding_disk_eq_maslovIndex_of_ambientFrame s hproj L hL h₀ hray
      u ψ hψ Γ hΓ)

end Disk

end JainFirst
