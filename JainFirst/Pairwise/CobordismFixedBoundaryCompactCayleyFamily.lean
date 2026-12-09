module

public import JainFirst.Native.NativeCompatibleCayleyFamily
public import JainFirst.Native.CompatibleCayleyTangentCoordinates
import all JainFirst.Native.CompatibleCayleyTangentCoordinates
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructureFamily
public import JainFirst.Floer.StripCore
import all TauCeti.Geometry.Manifold.VectorBundle.Translate
public import JainFirst.Native.NativeCompatibleCayleyShiftNeighborhood
public import Mathlib.Analysis.InnerProductSpace.Calculus
import all JainFirst.Native.NativeCompatibleCayleyFamily

/-! Native Cayley perturbations on an actual noncompact target. Only
the support of the varying coefficient, not the full ambient manifold,
needs to be compact. The complete base datum is retained off support. -/

public noncomputable section

open Bundle Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Floer JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "End" => E →L[ℝ] E
local notation "Time" => ℝ × M
local notation "EndAt" x:max => TangentSpace I x →L[ℝ] TangentSpace I x
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I

variable {Λ : Type} [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "Iλ" => 𝓘(ℝ, Λ)

/-- A fixed compact support suffices for one parameter ball, even with a
time-dependent base on a noncompact manifold. The family has exactly
the supplied Cayley coordinate formula; it fixes the whole complement
of the compact set as well as the reference parameter. -/
theorem exists_nativeCayleyParameterFamily_of_compactSupport
    (hσ : σ.IsNondegenerate)
    (hJ : ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x))
    (base : StripData σ)
    (C₀ : ∀ q : Time, EndAt q.2) (X : Λ → ∀ q : Time, EndAt q.2)
    (hC₀ : ∀ q, (C₀ q).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2))
    (hSmooth₀ : ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.2 (C₀ q)))
    (hX : ∀ b q, (X b q).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleTangentSpace (J.almostComplexStructureAt q.2))
    (hSmoothX : ContMDiff ((Iλ).prod Iₜ) (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Λ × Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.2.2 (X q.1 q.2)))
    (hZero : ∀ q, X 0 q = 0)
    {K : Set Time} (hK : IsCompact K)
    (hOff : ∀ b (q : Time), q ∉ K → X b q = 0)
    (hBase : ∀ q : Time, base.complexStructure.tangentEndomorphism q =
      compatibleCayleyFormula (show End from J.toEndomorphism q.2) (C₀ q)) :
    ∃ r > (0 : ℝ), ∃ pair : Λ → StripData σ,
      (∀ b, (pair b).hamiltonian = base.hamiltonian) ∧
      JointStripComplexSmooth (fun b ↦ (pair b).complexStructure) ∧
      (∀ (b : Λ) (q : Time),
        (fun C : EndAt q.2 ↦
          C.toLinearMap ∈ (hσ.symplecticFormAt q.2).compatibleCayleyBall
            (J.almostComplexStructureAt q.2) ∧
          (pair b).complexStructure.tangentEndomorphism q =
            compatibleCayleyFormula (show End from J.toEndomorphism q.2) C)
          (C₀ q + X ((OpenPartialHomeomorph.univBall (0 : Λ) r) b) q)) ∧
      ∀ (b : Λ) (q : Time), (b = 0 ∨ q ∉ K) →
        (pair b).complexStructure.tangentEndomorphism q = base.complexStructure.tangentEndomorphism q := by
  let C (q : Time × Λ) : EndAt q.1.2 := C₀ q.1 + X q.2 q.1
  have hC : ContMDiff ((Iₜ).prod Iλ) (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time × Λ ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.1.2 (C q)) :=
    (hSmooth₀.comp contMDiff_fst).add_sectionAlong
      (hSmoothX.comp (contMDiff_snd.prodMk contMDiff_fst))
  have hCompat (q : Time × Λ) : (C q).toLinearMap ∈
      (hσ.symplecticFormAt q.1.2).compatibleTangentSpace (J.almostComplexStructureAt q.1.2) := by
    obtain ⟨hB, hSelf⟩ := SymplecticForm.mem_compatibleCayleyBall.1 (hC₀ q.1)
    have hAnti := AlmostComplexStructure.mem_tangentSpace.2
      (eq_neg_iff_add_eq_zero.1 (SymplecticForm.mem_cayleyBall.1 hB).1)
    have hBase := (SymplecticForm.mem_compatibleTangentSpace_iff_isSelfAdjoint hAnti).2 hSelf
    exact Submodule.add_mem _ hBase (hX q.2 q.1)
  obtain ⟨r, hr, hSmall⟩ := exists_nativeCompatibleCayleyNeighborhood_at_valid_base σ J hσ
    (contMDiff_snd : ContMDiff Iₜ I ∞ (Prod.snd : Time → M))
    hK
    C hC (fun q _ ↦ by simpa only [C, hZero, add_zero] using hC₀ q) hCompat
  let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
  have hθ : ContDiff ℝ ∞ θ := OpenPartialHomeomorph.contDiff_univBall
  have hθr (b : Λ) : θ b ∈ ball (0 : Λ) r := by
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact θ.map_source (by rw [show θ.source = univ from OpenPartialHomeomorph.univBall_source ..]; trivial)
  let C' (q : Λ × Time) : EndAt q.2.2 := C (q.2, θ q.1)
  have hC' : ContMDiff ((Iλ).prod Iₜ) (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Λ × Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.2.2 (C' q)) :=
    hC.comp (contMDiff_snd.prodMk (hθ.contMDiff.comp contMDiff_fst))
  have hBall (q : Λ × Time) : (C' q).toLinearMap ∈
      (hσ.symplecticFormAt q.2.2).compatibleCayleyBall (J.almostComplexStructureAt q.2.2) := by
    by_cases hq : q.2 ∈ K
    · exact hSmall q.2 hq (θ q.1) (hθr q.1)
    · simpa only [C', C, hOff _ q.2 hq, add_zero] using hC₀ q.2
  obtain ⟨pair, hH, hSmooth, hEq, _⟩ :=
    exists_nativeCompatibleCayleyStripFamily σ hσ J hJ base C' hBall hC'
  refine ⟨r, hr, pair, hH, hSmooth, fun b q ↦ ⟨hBall (b, q), hEq (b, q)⟩, ?_⟩
  intro b q h
  have hx : X (θ b) q = 0 := by
    rcases h with rfl | ho
    · rw [show θ 0 = 0 from OpenPartialHomeomorph.univBall_apply_zero _ _]
      exact hZero q
    · exact hOff (θ b) q ho
  have he := hEq (b,q)
  change (pair b).complexStructure.tangentEndomorphism q =
    compatibleCayleyFormula (show End from J.toEndomorphism q.2) (C₀ q + X (θ b) q) at he
  rw [hx, add_zero, ← hBase] at he
  exact he

end JainFirst.Native.Slice.Block.F3
