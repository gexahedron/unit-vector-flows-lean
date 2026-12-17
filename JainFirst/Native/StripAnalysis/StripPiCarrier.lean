module

public import JainFirst.Native.BlockF2FibreTransport
import all JainFirst.Native.BlockF2FibreTransport

/-! Exact finite-coordinate decomposition of weighted strip jets and equation targets. -/

public noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripFibreTransportL stripFibreTransportL_ae)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

variable {ι : Type} [Fintype ι]
variable {V : ι → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]

local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

/-- The literal product of the moving plane constraints in the finite fibre. -/
@[expose] def stripPiPlanes (P : (∀ i : ι, Bool → ℝ → Submodule ℝ (V i))) (side : Bool) (s : ℝ) : Submodule ℝ (∀ i : ι, V i) :=
  Submodule.pi univ (fun i ↦ P i side s)

private def stripPiProjection (δ : ℝ) (P : (∀ i : ι, Bool → ℝ → Submodule ℝ (V i))) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : ι) :
    StripW1p δ (stripPiPlanes P) p →L[ℝ] StripW1p δ (P i) p :=
  stripFibreTransportL (ContinuousLinearMap.proj i) δ (stripPiPlanes P) (P i)
    (fun _ _ _ hx ↦ (Submodule.mem_pi.mp hx) i (mem_univ i)) p

private def stripPiInjection [DecidableEq ι] (δ : ℝ) (P : (∀ i : ι, Bool → ℝ → Submodule ℝ (V i))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (i : ι) : StripW1p δ (P i) p →L[ℝ] StripW1p δ (stripPiPlanes P) p :=
  stripFibreTransportL (ContinuousLinearMap.single ℝ V i) δ (P i) (stripPiPlanes P)
    (fun side s v hv ↦ Submodule.mem_pi.mpr (fun j _ ↦ by
      change Pi.single i v j ∈ P j side s
      by_cases hj : j = i
      · subst j
        change v ∈ P i side s at hv
        simpa only [Pi.single_eq_same] using hv
      · rw [Pi.single_eq_of_ne hj]
        exact Submodule.zero_mem _)) p

private theorem stripPiProjection_ae (δ : ℝ) (P : (∀ i : ι, Bool → ℝ → Submodule ℝ (V i))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (i : ι) (x : StripW1p δ (stripPiPlanes P) p) :
    (stripPiProjection δ P p i x).val =ᵐ[μStrip] fun z ↦
      ((x.val z).1 i, (x.val z).2.1 i, (x.val z).2.2 i) :=
  stripFibreTransportL_ae ..

private theorem stripPiInjection_ae [DecidableEq ι] (δ : ℝ) (P : (∀ i : ι, Bool → ℝ → Submodule ℝ (V i))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (i : ι) (x : StripW1p δ (P i) p) :
    (stripPiInjection δ P p i x).val =ᵐ[μStrip] fun z ↦
      (Pi.single i (x.val z).1, Pi.single i (x.val z).2.1, Pi.single i (x.val z).2.2) :=
  stripFibreTransportL_ae ..

private def stripPiSourceRead (δ : ℝ) (P : (∀ i : ι, Bool → ℝ → Submodule ℝ (V i))) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ (stripPiPlanes P) p →L[ℝ] ((i : ι) → StripW1p δ (P i) p) :=
  ContinuousLinearMap.pi (stripPiProjection δ P p)

private def stripPiSourceAssemble [DecidableEq ι] (δ : ℝ) (P : (∀ i : ι, Bool → ℝ → Submodule ℝ (V i))) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ((i : ι) → StripW1p δ (P i) p) →L[ℝ] StripW1p δ (stripPiPlanes P) p :=
  ∑ i, (stripPiInjection δ P p i).comp (ContinuousLinearMap.proj i)

private theorem stripPiSourceAssemble_ae [DecidableEq ι] (δ : ℝ) (P : (∀ i : ι, Bool → ℝ → Submodule ℝ (V i))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (x : (i : ι) → StripW1p δ (P i) p) :
    (stripPiSourceAssemble δ P p x).val =ᵐ[μStrip] fun z ↦
      ((fun i ↦ ((x i).val z).1), (fun i ↦ ((x i).val z).2.1), (fun i ↦ ((x i).val z).2.2)) := by
  let Y (i : ι) := (stripPiInjection δ P p i (x i)).val
  have hSum : (stripPiSourceAssemble δ P p x).val = ∑ i, Y i := by
    simp [stripPiSourceAssemble, Y, sum_apply]
  rw [hSum]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ Y,
    ae_all_iff.2 (fun i ↦ stripPiInjection_ae δ P p i (x i))] with z hz hi
  rw [hz, Finset.sum_apply]
  simp_rw [show ∀ i, Y i z =
      (Pi.single i ((x i).val z).1, Pi.single i ((x i).val z).2.1, Pi.single i ((x i).val z).2.2)
    from hi]
  let f₀ := ContinuousLinearMap.fst ℝ (∀ i : ι, V i) ((∀ i : ι, V i) × (∀ i : ι, V i))
  let f₁ := (ContinuousLinearMap.fst ℝ (∀ i : ι, V i) (∀ i : ι, V i)).comp (ContinuousLinearMap.snd ℝ (∀ i : ι, V i) ((∀ i : ι, V i) × (∀ i : ι, V i)))
  let f₂ := (ContinuousLinearMap.snd ℝ (∀ i : ι, V i) (∀ i : ι, V i)).comp (ContinuousLinearMap.snd ℝ (∀ i : ι, V i) ((∀ i : ι, V i) × (∀ i : ι, V i)))
  apply Prod.ext
  · change f₀ (∑ i, _) = _
    rw [map_sum]
    exact LinearMap.sum_single_apply V _
  apply Prod.ext
  · change f₁ (∑ i, _) = _
    rw [map_sum]
    exact LinearMap.sum_single_apply V _
  change f₂ (∑ i, _) = _
  rw [map_sum]
  exact LinearMap.sum_single_apply V _

private theorem stripPiSource_leftInverse (δ : ℝ) (P : (∀ i : ι, Bool → ℝ → Submodule ℝ (V i))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    [DecidableEq ι] : LeftInverse (stripPiSourceAssemble δ P p) (stripPiSourceRead δ P p) := by
  intro x
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [stripPiSourceAssemble_ae δ P p (stripPiSourceRead δ P p x),
    ae_all_iff.2 (fun i ↦ stripPiProjection_ae δ P p i x)] with z hz hi
  rw [hz]
  change ((fun i ↦ ((stripPiProjection δ P p i x).val z).1),
    (fun i ↦ ((stripPiProjection δ P p i x).val z).2.1),
    (fun i ↦ ((stripPiProjection δ P p i x).val z).2.2)) = x.val z
  simp only [hi]

private theorem stripPiSource_rightInverse (δ : ℝ) (P : (∀ i : ι, Bool → ℝ → Submodule ℝ (V i))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    [DecidableEq ι] : LeftInverse (stripPiSourceRead δ P p) (stripPiSourceAssemble δ P p) := by
  intro x
  ext1 i
  apply Subtype.ext
  apply Lp.ext
  change (stripPiProjection δ P p i (stripPiSourceAssemble δ P p x)).val =ᵐ[μStrip] (x i).val
  filter_upwards [stripPiProjection_ae δ P p i (stripPiSourceAssemble δ P p x),
    stripPiSourceAssemble_ae δ P p x] with z hz hi
  rw [hz, hi]

/-- Coordinate projection and assembly are inverse on the exact completed raw jets. -/
def stripPiSourceEquiv [DecidableEq ι] (δ : ℝ) (P : (∀ i : ι, Bool → ℝ → Submodule ℝ (V i))) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ (stripPiPlanes P) p ≃L[ℝ] ((i : ι) → StripW1p δ (P i) p) :=
  ContinuousLinearEquiv.equivOfInverse (stripPiSourceRead δ P p) (stripPiSourceAssemble δ P p)
    (stripPiSource_leftInverse δ P p) (stripPiSource_rightInverse δ P p)

theorem stripPiSourceEquiv_ae [DecidableEq ι] (δ : ℝ) (P : (∀ i : ι, Bool → ℝ → Submodule ℝ (V i))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : StripW1p δ (stripPiPlanes P) p) (i : ι) :
    (stripPiSourceEquiv δ P p x i).val =ᵐ[μStrip] fun z ↦
      ((x.val z).1 i, (x.val z).2.1 i, (x.val z).2.2 i) :=
  stripPiProjection_ae δ P p i x

theorem stripPiSourceEquiv_symm_ae [DecidableEq ι] (δ : ℝ) (P : (∀ i : ι, Bool → ℝ → Submodule ℝ (V i))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : (i : ι) → StripW1p δ (P i) p) :
    ((stripPiSourceEquiv δ P p).symm x).val =ᵐ[μStrip] fun z ↦
      ((fun i ↦ ((x i).val z).1), (fun i ↦ ((x i).val z).2.1), (fun i ↦ ((x i).val z).2.2)) :=
  stripPiSourceAssemble_ae δ P p x

private def stripPiTargetRead (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripLp (E := (∀ i : ι, V i)) p →L[ℝ] ((i : ι) → StripLp (E := V i) p) :=
  ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj i).compLpL p μStrip

private def stripPiTargetAssemble [DecidableEq ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ((i : ι) → StripLp (E := V i) p) →L[ℝ] StripLp (E := (∀ i : ι, V i)) p :=
  ∑ i, ((ContinuousLinearMap.single ℝ V i).compLpL p μStrip).comp (ContinuousLinearMap.proj i)

private theorem stripPiTargetAssemble_ae [DecidableEq ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : (i : ι) → StripLp (E := V i) p) :
    stripPiTargetAssemble p x =ᵐ[μStrip] fun z i ↦ x i z := by
  let Y (i : ι) := (ContinuousLinearMap.single ℝ V i).compLpL p μStrip (x i)
  have hSum : stripPiTargetAssemble p x = ∑ i, Y i := by
    simp [stripPiTargetAssemble, sum_apply, Y]
  rw [hSum]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ Y, ae_all_iff.2 (fun i ↦
    (ContinuousLinearMap.single ℝ V i).coeFn_compLpL (x i))] with z hz hi
  rw [hz, Finset.sum_apply]
  simp_rw [show ∀ i, Y i z = Pi.single i (x i z) from hi]
  exact LinearMap.sum_single_apply V _

private theorem stripPiTargetRead_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripLp (E := (∀ i : ι, V i)) p) (i : ι) :
    stripPiTargetRead p x i =ᵐ[μStrip] fun z ↦ x z i := by
  let T : (∀ j : ι, V j) →L[ℝ] V i := ContinuousLinearMap.proj i
  change T.compLpL p μStrip x =ᵐ[μStrip] fun z ↦ x z i
  exact T.coeFn_compLpL x

/-- The corresponding exact finite-coordinate equation target equivalence. -/
def stripPiTargetEquiv [DecidableEq ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripLp (E := (∀ i : ι, V i)) p ≃L[ℝ] ((i : ι) → StripLp (E := V i) p) :=
  ContinuousLinearEquiv.equivOfInverse (stripPiTargetRead p) (stripPiTargetAssemble p)
    (fun x ↦ by
      apply Lp.ext
      filter_upwards [stripPiTargetAssemble_ae p (stripPiTargetRead p x),
        ae_all_iff.2 (fun i ↦ stripPiTargetRead_ae p x i)] with z hz hi
      exact hz.trans (funext hi))
    (fun x ↦ by
      ext1 i
      apply Lp.ext
      filter_upwards [stripPiTargetRead_ae p (stripPiTargetAssemble p x) i,
        stripPiTargetAssemble_ae p x] with z hz hi
      rw [hz, hi])

theorem stripPiTargetEquiv_ae [DecidableEq ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripLp (E := (∀ i : ι, V i)) p) (i : ι) :
    stripPiTargetEquiv p x i =ᵐ[μStrip] fun z ↦ x z i :=
  stripPiTargetRead_ae p x i

end JainFirst.Native.StripAnalysis

