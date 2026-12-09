module

public import JainFirst.Native.BlockF3SmoothParameters
import all JainFirst.Native.BlockF3SmoothParameters
import all TauCeti.Analysis.Distribution.TestFunction.Banach
import all Mathlib.Analysis.Distribution.ContDiffMapSupportedIn

/-!
# A countable dense detecting family of relative smooth fields

The smooth supported field space embeds into the countable product of its
finite-order supported Banach spaces. It is therefore second countable.
The compatible frozen subspace inherits this property. Weighted synthesis
applied to a dense sequence consequently gives an actual smooth Banach family
with dense image among all relative smooth directions, not just a prescribed
finite list of tests.
-/

public noncomputable section

open Function Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions BoundedContinuousFunction

namespace JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (K : Compacts (ℝ × V))
  (σ : ℝ × V → SymplecticForm V) (J : ℝ × V → AlmostComplexStructure V) (U : Set V)

/-- The bounded finite-order reading of an actual smooth field. -/
def finiteReading (k : ℕ) :
    SmoothFields K →L[ℝ] NormedContDiffMapSupportedIn (ℝ × V) (V →L[ℝ] V) k K :=
  (NormedContDiffMapSupportedIn.continuousLinearEquiv ℝ (ℝ × V)
    (V →L[ℝ] V) k K).symm.toContinuousLinearMap.comp (ContDiffMapSupportedIn.monoCLM ℝ)

omit [FiniteDimensional ℝ V] in
/-- A finite-order reading retains the literal value of the smooth field. -/
theorem finiteReading_apply (k : ℕ) (f : SmoothFields K) (q : ℝ × V) :
    finiteReading K k f q = f q := by
  change ((ContDiffMapSupportedIn.monoCLM ℝ f :
    𝓓^{(k : ℕ∞)}_{K}(ℝ × V, V →L[ℝ] V)) : ℝ × V → V →L[ℝ] V) q = _
  simp

omit [FiniteDimensional ℝ V] in
/-- The smooth topology is induced by all the finite-order supported Banach readings. -/
theorem isInducing_finiteReadings :
    IsInducing (fun f : SmoothFields K ↦ fun k : ℕ ↦ finiteReading K k f) := by
  let X := ℝ × V
  let F := V →L[ℝ] V
  let R := fun f : SmoothFields K ↦ fun k : ℕ ↦ finiteReading K k f
  let T := fun (g : (k : ℕ) → NormedContDiffMapSupportedIn X F k K) ↦ fun k : ℕ ↦
    ContDiffMapSupportedIn.structureMapCLM ℝ (k : ℕ∞) k
      ((NormedContDiffMapSupportedIn.continuousLinearEquiv ℝ X F k K) (g k))
  have hR : Continuous R := continuous_pi fun k ↦ (finiteReading K k).continuous
  have hT : Continuous T := continuous_pi fun k ↦
    (ContDiffMapSupportedIn.structureMapCLM ℝ (k : ℕ∞) k).continuous.comp
      ((NormedContDiffMapSupportedIn.continuousLinearEquiv ℝ X F k K).continuous.comp
        (continuous_apply k))
  apply IsInducing.of_comp hR hT
  have heq : T ∘ R = fun f : SmoothFields K ↦ fun k : ℕ ↦
      ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k f := by
    funext f k
    ext x : 1
    simp only [T, R, Function.comp_apply, finiteReading, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    dsimp only [X, F]
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have hd := congrFun (ContDiffMapSupportedIn.structureMapCLM_top_apply ℝ (i := k) f) x
    rw [hd]
    have hr := congrFun
      (ContDiffMapSupportedIn.structureMapCLM_apply ℝ (n := (k : ℕ∞)) (K := K)
        (i := k) (ContDiffMapSupportedIn.monoCLM ℝ (K₂ := K) f)) x
    rw [hr]
    simp only [le_refl, ite_true]
    have hm' : ((ContDiffMapSupportedIn.monoCLM ℝ (K₂ := K) f :
        𝓓^{(k : ℕ∞)}_{K}(X, F)) : X → F) = f := by
      ext y
      simp
      rfl
    rw [hm']
  rw [heq]
  exact (ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM ℝ).isInducing

/-- The actual smooth supported endomorphism fields form a second-countable space. -/
instance secondCountable_smoothFields : SecondCountableTopology (SmoothFields K) :=
  (isInducing_finiteReadings K).secondCountableTopology

/-- The pointwise compatible, globally frozen smooth fields are second countable. -/
instance secondCountable_smoothRelativeDirections :
    SecondCountableTopology (SmoothRelativeDirections K σ J U) :=
  (show IsInducing (Subtype.val : SmoothRelativeDirections K σ J U → SmoothFields K) from
    IsInducing.subtypeVal).secondCountableTopology

/-- A fixed countable family dense among all smooth relative compatible directions. -/
def smoothTestingFamily : ℕ → SmoothRelativeDirections K σ J U :=
  denseSeq (SmoothRelativeDirections K σ J U)

/-- The chosen testing family is dense in the full relative smooth field topology. -/
theorem denseRange_smoothTestingFamily : DenseRange (smoothTestingFamily K σ J U) :=
  denseRange_denseSeq _

/-- One complete separable Banach space has dense image among all the actual
relative smooth fields. Thus every continuous cokernel test sees all those fields. -/
theorem denseRange_smoothParameterMap :
    DenseRange (smoothParameterMap K σ J U (smoothTestingFamily K σ J U)) := by
  apply denseRange_synthesisCarrierMap
  exact (denseRange_smoothTestingFamily K σ J U).mono
    (fun _ h ↦ Submodule.subset_span h)

end JainFirst.Native.Slice.Block.F3
