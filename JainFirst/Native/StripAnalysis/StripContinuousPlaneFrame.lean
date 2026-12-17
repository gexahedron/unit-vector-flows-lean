module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.VectorBundle.Contractible
public import TauCeti.Topology.VectorBundle.IdempotentRange

/-!
# A continuous frame of the range of a family of projections

This uses the actual range bundle inside the original fibre. Its trivialization gives
continuous finite frames on the whole compactified longitudinal axis.
-/

public noncomputable section

open Bundle Function Set
open scoped Topology

namespace JainFirst.Native.StripAnalysis

variable {B V : Type*} [TopologicalSpace B] [ContractibleSpace B] [ParacompactSpace B]
  [T2Space B] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A continuous family of fixed-rank projections over a contractible base has a continuous
injective operator frame whose range is exactly the given range at each point. -/
theorem exists_continuous_projection_frame
    (p : B → V →L[ℝ] V) (hp : Continuous p) (hi : ∀ s, IsIdempotentElem (p s)) (n : ℕ)
    (hn : ∀ s, Module.finrank ℝ (p s).range = n) :
    ∃ A : B → EuclideanSpace ℝ (Fin n) →L[ℝ] V,
      Continuous A ∧ (∀ s, Injective (A s)) ∧ (∀ s, (A s).range = (p s).range) := by
  classical
  let F := EuclideanSpace ℝ (Fin n)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hF (s : B) : Nonempty (F ≃L[ℝ] (p s).range) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [F, hn])⟩
  let := TauCeti.rangeFiberBundle hp hi hF
  let := TauCeti.rangeVectorBundle hp hi hF
  obtain ⟨e, he, hBase⟩ := TauCeti.exists_trivialization_baseSet_eq_univ_of_contractibleSpace
    ℝ F (fun s ↦ (p s).range)
  let := he
  have hm (s : B) : s ∈ e.baseSet := hBase ▸ mem_univ _
  let a (s : B) : F ≃L[ℝ] (p s).range := (e.continuousLinearEquivAt ℝ s (hm s)).symm
  let A (s : B) : F →L[ℝ] V := (p s).range.subtypeL ∘L (a s).toContinuousLinearMap
  have hcol (i : Fin n) : Continuous fun s ↦ A s (b i) := by
    let k : TotalSpace F (fun s ↦ (p s).range) → B × V := fun v ↦ (v.proj, (v.2 : V))
    have hk : Continuous k := (TauCeti.isEmbedding_totalSpace_range F p).continuous
    have hsymm : Continuous fun s : B ↦ e.toOpenPartialHomeomorph.symm (s, b i) :=
      e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        (continuous_id.prodMk continuous_const) (fun x ↦ by simp [e.target_eq, hBase])
    refine (continuous_snd.comp (hk.comp hsymm)).congr fun s ↦ ?_
    change (k (e.toOpenPartialHomeomorph.symm (s, b i))).2 = _
    rw [e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) s (hm s) (b i)]
    rfl
  refine ⟨A, ?_, fun s ↦ Subtype.val_injective.comp (a s).injective, ?_⟩
  · have hsum : Continuous (fun s : B ↦ ∑ i,
        ContinuousLinearMap.smulRightL ℝ F V (EuclideanSpace.proj i) (A s (b i))) :=
      continuous_finsetSum _ fun i _ ↦
        (ContinuousLinearMap.smulRightL ℝ F V (EuclideanSpace.proj i)).continuous.comp (hcol i)
    refine hsum.congr fun s ↦ ContinuousLinearMap.ext fun x ↦ ?_
    simp only [sum_apply, ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
      ← map_smul, ← map_sum]
    change A s (∑ i, x i • b i) = A s x
    exact congrArg (A s) (by simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr x)
  · intro s
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact (a s x).property
    · intro hv
      refine ⟨(a s).symm ⟨v, hv⟩, ?_⟩
      change ((a s) ((a s).symm ⟨v, hv⟩) : V) = v
      rw [ContinuousLinearEquiv.apply_symm_apply]

end JainFirst.Native.StripAnalysis

