module

public import JainFirst.DeterminantSquareFrame
public import JainFirst.RelativeLineWindingNaturality
import all JainFirst.DeterminantSquareBundle

/-!
# Squared determinant maps of actual complex bundle maps

A continuous complex-linear equivalence on each fibre induces a continuous
map on squared determinant lines. A fixed equivalence between the two model
spaces specifies the scalar determinant convention. Continuity follows from
the actual bundle map in local vector-bundle charts.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Filter TauCeti
open scoped Topology

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {B B' F G ι κ : Type} [TopologicalSpace B] [TopologicalSpace B']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  (C : VectorBundleCore ℂ B F ι) (D : VectorBundleCore ℂ B' G κ)
  (g : C(B, B')) (e : F ≃L[ℂ] G) (A : B → F ≃L[ℂ] G)

/-- The squared determinant of the actual fibre map, relative to the fixed
equivalence of model spaces. -/
def determinantSquareMapCoefficient (x : B) : ℂ :=
  (((e.symm : G →L[ℂ] F).comp (A x : F →L[ℂ] G)).det) ^ 2

omit [TopologicalSpace B] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
theorem determinantSquareMapCoefficient_ne_zero (x : B) :
    determinantSquareMapCoefficient e A x ≠ 0 :=
  pow_ne_zero 2 ((A x).trans e.symm).toLinearEquiv.isUnit_det'.ne_zero

/-- The actual map induced on the two squared determinant fibres. -/
def determinantSquareFibreEquiv (x : B) :
    (squaredDeterminantCore C).Fiber x ≃L[ℂ] (squaredDeterminantCore D).Fiber (g x) :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := ℂ)
    (Units.mk0 (determinantSquareMapCoefficient e A x)
      (determinantSquareMapCoefficient_ne_zero e A x))

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
theorem determinantSquareFibreEquiv_apply (x : B)
    (z : (squaredDeterminantCore C).Fiber x) :
    (determinantSquareFibreEquiv C D g e A x z : ℂ) =
      @Mul.mul ℂ inferInstance (determinantSquareMapCoefficient e A x) z := rfl

omit [FiniteDimensional ℂ G] in
/-- Continuity of the actual vector-bundle map implies continuity of its
induced squared determinant map, including across preferred-chart changes. -/
theorem continuous_determinantSquareFibreEquiv
    (hA : Continuous fun z : C.TotalSpace ↦ (⟨g z.proj, A z.proj z.2⟩ : D.TotalSpace)) :
    Continuous fun z : (squaredDeterminantCore C).TotalSpace ↦
      (⟨g z.proj, determinantSquareFibreEquiv C D g e A z.proj z.2⟩ :
        (squaredDeterminantCore D).TotalSpace) := by
  refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_
  let x₀ := z₀.proj
  let i := C.indexAt x₀
  let j := D.indexAt (g x₀)
  let S (x : B) := C.coordChange i (C.indexAt x) x
  let T (x : B) := D.coordChange (D.indexAt (g x)) j (g x)
  let M (x : B) : F →L[ℂ] G := (T x).comp ((A x : F →L[ℂ] G).comp (S x))
  have hM : ContinuousAt M x₀ := by
    apply continuousAt_clm_apply.2
    intro v
    have hs : ContinuousAt (fun x : B ↦ (⟨x, S x v⟩ : C.TotalSpace)) x₀ :=
      (C.localTriv i).continuousAt_symm_prodMk_left (C.mem_baseSet_at x₀)
    have ht := hA.continuousAt.comp hs
    exact ((FiberBundle.continuousAt_totalSpace G _).1 ht).2
  have hd : ContinuousAt
      (fun x : B ↦ (((e.symm : G →L[ℂ] F).comp (M x)).det) ^ 2) x₀ :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      (continuousAt_const.clm_comp hM)).pow 2
  have hp := (squaredDeterminantCore C).continuous_proj.continuousAt (x := z₀)
  have hz := ((FiberBundle.continuousAt_totalSpace ℂ
    (fun z : (squaredDeterminantCore C).TotalSpace ↦ z) (x₀ := z₀)).1 continuousAt_id).2
  change ContinuousAt (fun z : (squaredDeterminantCore C).TotalSpace ↦
    @Mul.mul ℂ inferInstance ((C.coordChange (C.indexAt z.proj) i z.proj).det ^ 2) z.2) z₀ at hz
  refine (FiberBundle.continuousAt_totalSpace ℂ _).2 ⟨g.continuous.continuousAt.comp hp, ?_⟩
  have hc := (hd.comp hp).mul hz
  apply hc.congr_of_eventuallyEq
  have hi : ∀ᶠ z : (squaredDeterminantCore C).TotalSpace in 𝓝 z₀,
      z.proj ∈ C.baseSet i := hp ((C.isOpen_baseSet i).mem_nhds (C.mem_baseSet_at x₀))
  filter_upwards [hi] with z hzi
  let a : ℂ := z.2
  have hcomp : (S z.proj).comp (C.coordChange (C.indexAt z.proj) i z.proj) =
      ContinuousLinearMap.id ℂ F := by
    ext v
    exact (C.coordChange_comp (C.indexAt z.proj) i (C.indexAt z.proj) z.proj
      ⟨⟨C.mem_baseSet_at z.proj, hzi⟩, C.mem_baseSet_at z.proj⟩ v).trans
      (C.coordChange_self (C.indexAt z.proj) z.proj (C.mem_baseSet_at z.proj) v)
  have hdet : (S z.proj).det * (C.coordChange (C.indexAt z.proj) i z.proj).det = 1 := by
    rw [← ContinuousLinearMap.det_comp, hcomp, ContinuousLinearMap.det_id]
  change (T z.proj).det ^ 2 * (determinantSquareMapCoefficient e A z.proj * a) =
    (((e.symm : G →L[ℂ] F).comp (M z.proj)).det) ^ 2 *
      ((C.coordChange (C.indexAt z.proj) i z.proj).det ^ 2 * a)
  dsimp only [M]
  rw [e.det_symm_comp_comp_comp]
  unfold determinantSquareMapCoefficient
  calc
    _ = (T z.proj).det ^ 2 * (((e.symm : G →L[ℂ] F).comp (A z.proj : F →L[ℂ] G)).det) ^ 2 *
        ((S z.proj).det * (C.coordChange (C.indexAt z.proj) i z.proj).det) ^ 2 * a := by
      rw [hdet]
      ring
    _ = _ := by ring

/-- The induced actual map of squared determinant Thom pairs. -/
def determinantSquareThomPairMap
    (hA : Continuous fun z : C.TotalSpace ↦ (⟨g z.proj, A z.proj z.2⟩ : D.TotalSpace)) :
    thomPair ℂ (squaredDeterminantCore C).Fiber ⟶
      thomPair ℂ (squaredDeterminantCore D).Fiber :=
  complexLineThomPairMap g (determinantSquareFibreEquiv C D g e A)
    (continuous_determinantSquareFibreEquiv C D g e A hA)

end JainFirst
