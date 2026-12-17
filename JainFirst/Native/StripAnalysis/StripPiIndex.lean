module

public import JainFirst.Native.StripAnalysis.StripPiCarrier
public import JainFirst.Native.StripAnalysis.StripPiFredholm

/-! Completed product strip operator conjugacy and its actual Fredholm index. -/

public noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripConstantPrincipal stripConstantPrincipal_ae
  stripFibreTransport stripFibreTargetTransport stripConstantPrincipal_fibreTransport)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {ι : Type} [Fintype ι]
variable {V : ι → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]


/-- All three raw jet slots and the weighted residual decompose componentwise
for a product constant-principal operator and a product of moving trace planes. -/
theorem stripConstantPrincipal_piMap_components [DecidableEq ι]
    (δ : ℝ) (P : (∀ i : ι, Bool → ℝ → Submodule ℝ (V i))) (J : ∀ i, V i →L[ℝ] V i) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (stripPiTargetEquiv (V := V) p).toContinuousLinearMap.comp
        (stripConstantPrincipal (ContinuousLinearMap.piMap J) δ (stripPiPlanes P) p) =
      (ContinuousLinearMap.piMap (fun i ↦ stripConstantPrincipal (J i) δ (P i) p)).comp
        (stripPiSourceEquiv δ P p).toContinuousLinearMap := by
  ext1 x
  ext1 i
  apply Lp.ext
  let A := stripConstantPrincipal (ContinuousLinearMap.piMap J) δ (stripPiPlanes P) p
  let B := fun i ↦ stripConstantPrincipal (J i) δ (P i) p
  let X := stripPiSourceEquiv δ P p x i
  let Y := stripPiTargetEquiv (V := V) p (A x) i
  change Y =ᵐ[volume.restrict Floer.openStrip] B i X
  filter_upwards [stripPiTargetEquiv_ae p (A x) i,
    stripConstantPrincipal_ae (ContinuousLinearMap.piMap J) δ (stripPiPlanes P) p x,
    stripConstantPrincipal_ae (J i) δ (P i) p X,
    stripPiSourceEquiv_ae δ P p x i] with z hY hA hB hX
  change Y z = _ at hY
  change A x z = _ at hA
  change B i X z = _ at hB
  change X.val z = _ at hX
  rw [hY, hA, hB, hX]
  rfl

/-- The genuine weighted strip operator with product principal and trace
planes is Fredholm with index equal to the sum of the actual factor indices. -/
theorem fredholm_index_stripConstantPrincipal_piMap [∀ i, CompleteSpace (V i)]
    (δ : ℝ) (P : (∀ i : ι, Bool → ℝ → Submodule ℝ (V i))) (J : ∀ i, V i →L[ℝ] V i) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (h : ∀ i, (stripConstantPrincipal (J i) δ (P i) p).IsFredholm) :
    (stripConstantPrincipal (ContinuousLinearMap.piMap J) δ (stripPiPlanes P) p).IsFredholm ∧
      (stripConstantPrincipal (ContinuousLinearMap.piMap J) δ (stripPiPlanes P) p).index =
        ∑ i, (stripConstantPrincipal (J i) δ (P i) p).index := by
  classical
  let : ∀ i, CompleteSpace (StripW1p (E := V i) δ (P i) p) :=
    fun _ ↦ Submodule.topologicalClosure.completeSpace _
  let e := stripPiSourceEquiv δ P p
  let t := stripPiTargetEquiv (V := V) p
  let D := stripConstantPrincipal (ContinuousLinearMap.piMap J) δ (stripPiPlanes P) p
  let d := fun i ↦ stripConstantPrincipal (J i) δ (P i) p
  let F := ContinuousLinearMap.piMap d
  have hEq : t.toContinuousLinearMap.comp D = F.comp e.toContinuousLinearMap :=
    stripConstantPrincipal_piMap_components δ P J p
  obtain ⟨hF, hI⟩ := fredholm_index_piMap d h
  refine ⟨(ContinuousLinearMap.isFredholm_iff_of_comp_eq (T := D) e t hEq).mpr hF, ?_⟩
  calc
    D.index = (t.toContinuousLinearMap.comp D).index := (D.index_equiv_comp t).symm
    _ = (F.comp e.toContinuousLinearMap).index := congrArg ContinuousLinearMap.index hEq
    _ = F.index := F.index_comp_equiv e
    _ = _ := hI

/-- The split index calculation also applies after a supplied exact constant
fibre equivalence. Its source uses the original fibre norm and original
moving trace planes. -/
theorem fredholm_index_stripConstantPrincipal_of_pi_transport [∀ i, CompleteSpace (V i)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : W ≃L[ℝ] (∀ i : ι, V i)) (K : W →L[ℝ] W) (J : ∀ i, V i →L[ℝ] V i)
    (hJ : ∀ v, A (K v) = ContinuousLinearMap.piMap J (A v))
    (δ : ℝ) (Q : Bool → ℝ → Submodule ℝ W) (P : (∀ i : ι, Bool → ℝ → Submodule ℝ (V i)))
    (hA : ∀ side s, MapsTo A (Q side s) (stripPiPlanes P side s))
    (hB : ∀ side s, MapsTo A.symm (stripPiPlanes P side s) (Q side s))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (h : ∀ i, (stripConstantPrincipal (J i) δ (P i) p).IsFredholm) :
    (stripConstantPrincipal K δ Q p).IsFredholm ∧
      (stripConstantPrincipal K δ Q p).index = ∑ i, (stripConstantPrincipal (J i) δ (P i) p).index := by
  let D := stripConstantPrincipal K δ Q p
  let F := stripConstantPrincipal (ContinuousLinearMap.piMap J) δ (stripPiPlanes P) p
  let e := stripFibreTransport A δ Q (stripPiPlanes P) hA hB p
  let t := stripFibreTargetTransport A p
  have hEq : t.toContinuousLinearMap.comp D = F.comp e.toContinuousLinearMap :=
    (stripConstantPrincipal_fibreTransport A K (ContinuousLinearMap.piMap J) hJ
      δ Q (stripPiPlanes P) hA hB p).symm
  obtain ⟨hF, hI⟩ := fredholm_index_stripConstantPrincipal_piMap δ P J p h
  refine ⟨(ContinuousLinearMap.isFredholm_iff_of_comp_eq (T := D) e t hEq).mpr hF, ?_⟩
  calc
    D.index = (t.toContinuousLinearMap.comp D).index := (D.index_equiv_comp t).symm
    _ = (F.comp e.toContinuousLinearMap).index := congrArg ContinuousLinearMap.index hEq
    _ = F.index := F.index_comp_equiv e
    _ = _ := hI

end JainFirst.Native.StripAnalysis

