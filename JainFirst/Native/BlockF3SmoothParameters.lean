module

public import JainFirst.Native.BlockF3Parameters
public import TauCeti.Analysis.LocallyConvex.WeightedSynthesis
import all TauCeti.Analysis.Distribution.TestFunction.Banach
import all JainFirst.StripCompatibleParameters

/-!
# Smooth relative Banach parameters by weighted synthesis

Floer's smooth Banach-space construction is applied to actual smooth supported
compatible directions, with exact vanishing at both boundary times and on the
corner neighbourhood. The countable test family is part of the input. Every
test belongs to the image, and joint evaluation is smooth at every derivative
order. In particular there is no common finite differentiability cutoff in
this parameter space.

This uses Tau Ceti's weighted synthesis theorem, rather than assuming that a
chosen smooth Banach space contains arbitrary smooth test functions. Choosing
a detecting countable family on the global target remains a geometric step.
-/

public noncomputable section

open Filter Function Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal NNReal

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (K : Compacts (ℝ × V))
  (σ : ℝ × V → SymplecticForm V) (J : ℝ × V → AlmostComplexStructure V) (U : Set V)

/-- Smooth endomorphism fields supported in the specified compact target-time set. -/
abbrev SmoothFields := 𝓓_{K}(ℝ × V, V →L[ℝ] V)

private def smoothEval (q : ℝ × V) : SmoothFields K →L[ℝ] (V →L[ℝ] V) where
  toFun f := f q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const q

private def forgetEnd : (V →L[ℝ] V) →ₗ[ℝ] Module.End ℝ V where
  toFun A := A.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Actual smooth supported compatible tangent fields with the full frozen-set constraint. -/
def SmoothRelativeDirections : Submodule ℝ (SmoothFields K) :=
  (⨅ q, ((σ q).compatibleTangentSpace (J q)).comap
    (forgetEnd.comp (smoothEval K q).toLinearMap)) ⊓
    ⨅ q ∈ frozenSet U, (smoothEval K q).ker

/-- The inherited smooth-field uniformity respects addition of relative fields. -/
instance isUniformAddGroup_smoothRelativeDirections :
    IsUniformAddGroup (SmoothRelativeDirections K σ J U) :=
  (SmoothRelativeDirections K σ J U).toAddSubgroup.isUniformAddGroup

omit [FiniteDimensional ℝ V] in
/-- Membership consists exactly of compatibility and the prescribed pointwise zeros. -/
theorem mem_smoothRelativeDirections (Y : SmoothFields K) :
    Y ∈ SmoothRelativeDirections K σ J U ↔
      (∀ q, (Y q).toLinearMap ∈ (σ q).compatibleTangentSpace (J q)) ∧
        EqOn (Y : ℝ × V → V →L[ℝ] V) 0 (frozenSet U) := by
  simp only [SmoothRelativeDirections, Submodule.mem_inf, Submodule.mem_iInf,
    Submodule.mem_comap, LinearMap.mem_ker]
  rfl

/-- The exact compatible and relative constraints are closed in the smooth topology. -/
theorem isClosed_smoothRelativeDirections :
    IsClosed (SmoothRelativeDirections K σ J U : Set (SmoothFields K)) := by
  have heq : (SmoothRelativeDirections K σ J U : Set (SmoothFields K)) =
      (⋂ q, (smoothEval K q) ⁻¹'
        (((σ q).compatibleTangentSpace (J q)).comap forgetEnd : Set (V →L[ℝ] V))) ∩
      ⋂ q ∈ frozenSet U, (smoothEval K q) ⁻¹' {0} := by
    ext Y
    simp only [mem_smoothRelativeDirections, mem_inter_iff, mem_iInter,
      mem_preimage, SetLike.mem_coe, Submodule.mem_comap, mem_singleton_iff]
    rfl
  rw [heq]
  exact (isClosed_iInter fun q ↦
    (Submodule.isClosed_of_finiteDimensional _).preimage (smoothEval K q).continuous).inter
    (isClosed_biInter fun q _ ↦ isClosed_singleton.preimage (smoothEval K q).continuous)

/-- Closed relative smooth fields form a complete locally convex space. -/
instance completeSpace_smoothRelativeDirections :
    CompleteSpace (SmoothRelativeDirections K σ J U) :=
  (isClosed_smoothRelativeDirections K σ J U).completeSpace_coe

/-- The actual derivative seminorms on the relative smooth-field space. -/
def smoothSeminorms : SeminormFamily ℝ (SmoothRelativeDirections K σ J U) ℕ :=
  fun m ↦ (ContDiffMapSupportedIn.seminorm ℝ (ℝ × V) (V →L[ℝ] V) ⊤ K m).comp
    (SmoothRelativeDirections K σ J U).subtype

omit [FiniteDimensional ℝ V] in
/-- The derivative seminorms generate precisely the inherited smooth topology. -/
theorem smoothWithSeminorms : WithSeminorms (smoothSeminorms K σ J U) :=
  (show IsInducing ((SmoothRelativeDirections K σ J U).subtype) from
    IsInducing.subtypeVal).withSeminorms (ContDiffMapSupportedIn.withSeminorms ..)

/-- Finite derivative controls used to choose the synthesis weights. -/
def testBounds (e : ℕ → SmoothRelativeDirections K σ J U) (m ν : ℕ) : ℝ≥0 :=
  ⟨smoothSeminorms K σ J U m (e ν), apply_nonneg _ _⟩

omit [FiniteDimensional ℝ V] in
/-- The chosen controls are the actual seminorm values of the testing fields. -/
theorem testBound (e : ℕ → SmoothRelativeDirections K σ J U) (m ν : ℕ) :
    smoothSeminorms K σ J U m (e ν) ≤ testBounds K σ J U e m ν := le_rfl

/-- A separable Banach space of smooth relative directions containing the chosen tests. -/
abbrev SmoothParameters (e : ℕ → SmoothRelativeDirections K σ J U) :=
  SynthesisCarrier (smoothWithSeminorms K σ J U) (testBound K σ J U e)

/-- The smooth parameter space is complete. -/
theorem completeSpace_smoothParameters (e : ℕ → SmoothRelativeDirections K σ J U) :
    CompleteSpace (SmoothParameters K σ J U e) := inferInstance

/-- The smooth parameter space is second countable, even though its elements are smooth. -/
theorem secondCountable_smoothParameters (e : ℕ → SmoothRelativeDirections K σ J U) :
    SecondCountableTopology (SmoothParameters K σ J U e) := inferInstance

/-- The injective inclusion into actual compatible, frozen smooth fields. -/
def smoothParameterMap (e : ℕ → SmoothRelativeDirections K σ J U) :
    SmoothParameters K σ J U e →L[ℝ] SmoothRelativeDirections K σ J U :=
  synthesisCarrierMap (smoothWithSeminorms K σ J U) (testBound K σ J U e)

/-- The smooth Banach parameters represent actual distinct endomorphism fields. -/
theorem smoothParameterMap_injective (e : ℕ → SmoothRelativeDirections K σ J U) :
    Injective (smoothParameterMap K σ J U e) :=
  synthesisCarrierMap_injective (smoothWithSeminorms K σ J U) (testBound K σ J U e)

/-- Every selected smooth detecting test is exactly represented by a Banach parameter. -/
theorem exists_smoothParameterMap_eq (e : ℕ → SmoothRelativeDirections K σ J U) (ν : ℕ) :
    ∃ Y, smoothParameterMap K σ J U e Y = e ν :=
  exists_synthesisCarrierMap_eq (smoothWithSeminorms K σ J U) (testBound K σ J U e) ν

private def finiteOrderReading (e : ℕ → SmoothRelativeDirections K σ J U) (k : ℕ) :
    SmoothParameters K σ J U e →L[ℝ]
      NormedContDiffMapSupportedIn (ℝ × V) (V →L[ℝ] V) k K :=
  ((NormedContDiffMapSupportedIn.continuousLinearEquiv ℝ (ℝ × V)
    (V →L[ℝ] V) k K).symm.toContinuousLinearMap).comp
      ((ContDiffMapSupportedIn.monoCLM ℝ).comp
      ((⟨(SmoothRelativeDirections K σ J U).subtype, continuous_subtype_val⟩ :
        SmoothRelativeDirections K σ J U →L[ℝ] SmoothFields K).comp
          (smoothParameterMap K σ J U e)))

private theorem finiteOrderReading_apply
    (e : ℕ → SmoothRelativeDirections K σ J U) (k : ℕ)
    (Y : SmoothParameters K σ J U e) (q : ℝ × V) :
    finiteOrderReading K σ J U e k Y q = (smoothParameterMap K σ J U e Y).val q := by
  change ((ContDiffMapSupportedIn.monoCLM ℝ
    (smoothParameterMap K σ J U e Y).val :
      𝓓^{(k : ℕ∞)}_{K}(ℝ × V, V →L[ℝ] V)) : ℝ × V → V →L[ℝ] V) q = _
  simp

/-- Evaluation of actual fields is jointly smooth in the Banach parameter and target-time.
Every finite derivative order is obtained from its bounded finite-order reading. -/
theorem contDiff_smoothParameter_eval (e : ℕ → SmoothRelativeDirections K σ J U) :
    ContDiff ℝ ∞ (fun q : SmoothParameters K σ J U e × (ℝ × V) ↦
      (smoothParameterMap K σ J U e q.1).val q.2) := by
  rw [contDiff_infty]
  intro k
  have h := (contDiff_supportedEval (X := ℝ × V) (F := V →L[ℝ] V) (k := k)
    (K := K)).comp
      (((finiteOrderReading K σ J U e k).contDiff.comp contDiff_fst).prodMk contDiff_snd)
  simpa only [Function.comp_def, finiteOrderReading_apply] using h

/-- The smooth family preserves the full prescribed frozen set exactly. -/
theorem smoothParameter_frozen (e : ℕ → SmoothRelativeDirections K σ J U)
    (Y : SmoothParameters K σ J U e) :
    EqOn ((smoothParameterMap K σ J U e Y).val : ℝ × V → V →L[ℝ] V)
      0 (frozenSet U) :=
  (mem_smoothRelativeDirections K σ J U _).1 (smoothParameterMap K σ J U e Y).property |>.2

/-- Weighted-synthesis parameters give genuine compatible structures by exponential conjugation. -/
def smoothCompatibleFamily (e : ℕ → SmoothRelativeDirections K σ J U)
    (Y : SmoothParameters K σ J U e) (q : ℝ × V) : AlmostComplexStructure V :=
  (J q).tangentPath ((smoothParameterMap K σ J U e Y).val q) 1

/-- Every structure in the constructed smooth family is compatible. -/
theorem compatible_smoothCompatibleFamily (e : ℕ → SmoothRelativeDirections K σ J U)
    (hJ : ∀ q, (σ q).Compatible (J q)) (Y : SmoothParameters K σ J U e) (q : ℝ × V) :
    (σ q).Compatible (smoothCompatibleFamily K σ J U e Y q) := by
  exact (hJ q).tangentPath
    (((mem_smoothRelativeDirections K σ J U _).1
      (smoothParameterMap K σ J U e Y).property).1 q) 1

/-- The entire boundary-time slices and the corner neighbourhood are fixed by every parameter. -/
theorem smoothCompatibleFamily_frozen (e : ℕ → SmoothRelativeDirections K σ J U)
    (Y : SmoothParameters K σ J U e) {q : ℝ × V} (hq : q ∈ frozenSet U) :
    smoothCompatibleFamily K σ J U e Y q = J q := by
  apply AlmostComplexStructure.ext
  intro v
  have hzero := smoothParameter_frozen K σ J U e Y hq
  have h := congrArg (fun A : V →L[ℝ] V ↦ A v)
    ((J q).toContinuousLinearMap_tangentPath ((smoothParameterMap K σ J U e Y).val q) 1)
  simpa [smoothCompatibleFamily, hzero] using h

/-- Joint smoothness of the actual compatible family, with no finite order cutoff. -/
theorem contDiff_smoothCompatibleFamily (e : ℕ → SmoothRelativeDirections K σ J U)
    (hJ : ContDiff ℝ ∞ fun q ↦ LinearMap.toContinuousLinearMap (J q).toLinearMap) :
    ContDiff ℝ ∞ (fun p : SmoothParameters K σ J U e × (ℝ × V) ↦
      LinearMap.toContinuousLinearMap
        (smoothCompatibleFamily K σ J U e p.1 p.2).toLinearMap) := by
  apply contMDiff_iff_contDiff.1
  intro p
  exact AlmostComplexStructure.contMDiffAt_tangentPath
    ((hJ.comp contDiff_snd).contMDiff p)
    ((contDiff_smoothParameter_eval K σ J U e).contMDiff p) (contMDiff_const p)

end JainFirst.Native.Slice.Block.F3
