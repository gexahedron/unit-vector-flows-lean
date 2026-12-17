module

public import JainFirst.Native.SmoothAmbientHilbertParameters
public import JainFirst.Native.NativeCompatibleDirections
import all JainFirst.Native.NativeCompatibleDirections
public import JainFirst.Native.NativeCompatibleCayleyNeighborhood
public import JainFirst.Native.NativeCompatibleCayleyFamily
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientEndomorphism
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientEndomorphism
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! An actual relative family in one complete separable Hilbert parameter. -/

public noncomputable section

open Bundle Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 190000

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  (σ : SmoothTwoForm I M) (hσ : σ.IsNondegenerate) (J : SmoothAlmostComplexStructure I M)
  (i : M → A) (normalize : A → M)

local notation "Λ" => HilbertParameters
local notation "Time" => (ℝ × M)
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I
local notation "Iλ" => 𝓘(ℝ, HilbertParameters)
local notation "EndAt" x:max => (TangentSpace I x →L[ℝ] TangentSpace I x)

/-- The actual ambient smooth dictionary, restricted to the native tangent
bundle and projected to the fixed reference compatible directions. -/
def nativeRelativeHilbertCoefficient (K : Compacts (ℝ × A)) (χ : ℝ × A → ℝ)
    (param : Λ) (q : Time) : EndAt q.2 :=
  nativeCompatibleDirection σ J q.2
    (spatialRestrictEndomorphism i normalize q.2
      (χ (q.1, i q.2) • smoothAmbientHilbertMap K param (q.1, i q.2)))

omit [FiniteDimensional ℝ E] [CompactSpace M] in
theorem nativeRelativeHilbertCoefficient_zero_of_cutoff
    (K : Compacts (ℝ × A)) (χ : ℝ × A → ℝ) (param : Λ) (q : Time)
    (hq : χ (q.1, i q.2) = 0) :
    nativeRelativeHilbertCoefficient σ J i normalize K χ param q = 0 := by
  ext v
  simp [nativeRelativeHilbertCoefficient, hq, nativeCompatibleDirection, nativeSymplecticSkewSum,
    spatialRestrictEndomorphism]

omit [FiniteDimensional ℝ E] [CompactSpace M] in
theorem nativeRelativeHilbertCoefficient_zero_parameter
    (K : Compacts (ℝ × A)) (χ : ℝ × A → ℝ) (q : Time) :
    nativeRelativeHilbertCoefficient σ J i normalize K χ 0 q = 0 := by
  ext v
  simp [nativeRelativeHilbertCoefficient, nativeCompatibleDirection, nativeSymplecticSkewSum,
    spatialRestrictEndomorphism]

variable {U : Set A} (hU : IsOpen U) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
  (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U)
  (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)

omit [CompactSpace M] in
include hσ hU hi hN hdom hleft in
theorem contMDiff_nativeRelativeHilbertCoefficient
    (K : Compacts (ℝ × A)) (χ : ℝ × A → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    ContMDiff (ModelWithCorners.prod Iλ Iₜ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : Λ × Time ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ EndAt x) p.2.2
        (nativeRelativeHilbertCoefficient σ J i normalize K χ p.1 p.2)) := by
  have hx : ContMDiff (ModelWithCorners.prod Iλ Iₜ) I ∞ (fun p : Λ × Time ↦ p.2.2) :=
    contMDiff_snd.comp contMDiff_snd
  have ht : ContMDiff (ModelWithCorners.prod Iλ Iₜ) 𝓘(ℝ) ∞ (fun p : Λ × Time ↦ p.2.1) :=
    contMDiff_fst.comp contMDiff_snd
  have hq := ht.prodMk_space (hi.comp hx)
  have heval := (contDiff_smoothAmbientHilbertMap_eval K).contMDiff.comp
    (contMDiff_fst.prodMk_space hq)
  have hscale := (hχ.contMDiff.comp hq).smul heval
  exact contMDiff_nativeCompatibleDirection_along σ J hσ hx
    (contMDiff_spatialRestrictEndomorphism_along i normalize hU hi hN hdom hleft hx hscale)

include hσ hU hi hN hdom hleft in
/-- Construct one actual family of strip data. It retains the exact Hamiltonian,
the reference complex structure outside the physical free region, and the
literal fibrewise Cayley coefficient formula on the whole parameter space. -/
theorem exists_nativeRelativeHilbertFamily
    (hJ : ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x))
    (base : StripData (I := I) (M := M) σ)
    {O : Set (ℝ × M)} (hO : IsOpen O) (hOt : O ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) :
    ∃ (K : Compacts (ℝ × A)) (χ : ℝ × A → ℝ) (r : ℝ)
      (pair : Λ → StripData (I := I) (M := M) σ),
      Icc (0 : ℝ) 1 ×ˢ range i ⊆ interior (K : Set (ℝ × A)) ∧
      ContDiff ℝ ∞ χ ∧ 0 < r ∧
      (∀ q : Time, χ (q.1, i q.2) ≠ 0 ↔ q ∈ O) ∧
      (∀ param, (pair param).hamiltonian = base.hamiltonian) ∧
      JointStripComplexSmooth (fun param ↦ (pair param).complexStructure) ∧
      (∀ q : Λ × Time,
        (fun C : TangentSpace I q.2.2 →L[ℝ] TangentSpace I q.2.2 ↦
          C.toLinearMap ∈ (hσ.symplecticFormAt q.2.2).compatibleCayleyBall
            (J.almostComplexStructureAt q.2.2) ∧
          (pair q.1).complexStructure.tangentEndomorphism q.2 =
            J.toEndomorphism q.2.2 * (1 + C) * Ring.inverse (1 - C))
          (nativeRelativeHilbertCoefficient σ J i normalize K χ
            ((OpenPartialHomeomorph.univBall (0 : Λ) r) q.1) q.2)) ∧
      (∀ q : Time, (pair 0).complexStructure.tangentEndomorphism q = J.toEndomorphism q.2) ∧
      ∀ (param : Λ) (q : Time), q ∉ O →
        (pair param).complexStructure.tangentEndomorphism q = J.toEndomorphism q.2 := by
  let Isc : Set (ℝ × A) := Icc (0 : ℝ) 1 ×ˢ range i
  have hIsc : IsCompact Isc := isCompact_Icc.prod (isCompact_range hi.continuous)
  obtain ⟨K₀, hK₀, hKI⟩ := exists_compact_superset hIsc
  let K : Compacts (ℝ × A) := ⟨K₀, hK₀⟩
  let P := (univ : Set ℝ) ×ˢ U
  let read (p : ℝ × A) : Time := (p.1, normalize p.2)
  have hRead : ContinuousOn read P :=
    continuous_fst.continuousOn.prodMk
      (hN.continuousOn.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2))
  have hOpen := hRead.isOpen_inter_preimage (isOpen_univ.prod hU) hO
  obtain ⟨χ, hχsupport, hχ, _⟩ := hOpen.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hcut (q : Time) : χ (q.1, i q.2) ≠ 0 ↔ q ∈ O := by
    rw [← Function.mem_support, hχsupport]
    change ((q.1, i q.2) ∈ P ∧ (q.1, normalize (i q.2)) ∈ O) ↔ q ∈ O
    rw [hleft q.2]
    exact and_iff_right ⟨mem_univ _, hdom (mem_univ q.2)⟩
  let c (q : Time × Λ) :=
    nativeRelativeHilbertCoefficient σ J i normalize K χ q.2 q.1
  have hc : ContMDiff (ModelWithCorners.prod Iₜ Iλ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Time × Λ ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ EndAt x)
        q.1.2 (c q)) := by
    have hc' := contMDiff_nativeRelativeHilbertCoefficient σ hσ J i normalize hU hi hN hdom hleft K χ hχ
    exact hc'.comp (contMDiff_snd.prodMk contMDiff_fst)
  have hInv : σ.Invariant J := σ.invariant_iff.2 (fun x v w ↦ by
    simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      ContinuousLinearMap.coe_coe] using (hJ x).invariant_apply v w)
  have hcCompat (q : Time × Λ) : (c q).toLinearMap ∈
      (hσ.symplecticFormAt q.1.2).compatibleTangentSpace (J.almostComplexStructureAt q.1.2) :=
    nativeCompatibleDirection_mem σ J hσ hInv _ _
  have hcZero (q : Time) : c (q, 0) = 0 :=
    nativeRelativeHilbertCoefficient_zero_parameter σ J i normalize K χ q
  obtain ⟨r, hr, hsmall⟩ := exists_nativeCompatibleCayleyNeighborhood σ J hσ hJ
    (contMDiff_snd : ContMDiff Iₜ I ∞ (Prod.snd : Time → M))
    (isCompact_Icc.prod isCompact_univ : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)))
    c hc hcZero hcCompat
  let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
  have hθ : ContDiff ℝ ∞ θ := OpenPartialHomeomorph.contDiff_univBall
  have hθr (param : Λ) : θ param ∈ ball (0 : Λ) r := by
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    apply θ.map_source
    rw [show θ.source = univ from OpenPartialHomeomorph.univBall_source ..]
    exact mem_univ _
  let C (q : Λ × Time) := c (q.2, θ q.1)
  have hC : ContMDiff (ModelWithCorners.prod Iλ Iₜ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Λ × Time ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ EndAt x)
        q.2.2 (C q)) :=
    hc.comp (contMDiff_snd.prodMk (hθ.contMDiff.comp contMDiff_fst))
  have hCball (q : Λ × Time) : (C q).toLinearMap ∈
      (hσ.symplecticFormAt q.2.2).compatibleCayleyBall (J.almostComplexStructureAt q.2.2) := by
    by_cases ht : q.2.1 ∈ Icc (0 : ℝ) 1
    · exact hsmall q.2 ⟨ht, mem_univ _⟩ (θ q.1) (hθr q.1)
    · have hq : q.2 ∉ O := fun h ↦ ht (Ioo_subset_Icc_self (hOt h).1)
      have hcz : C q = 0 :=
        nativeRelativeHilbertCoefficient_zero_of_cutoff σ J i normalize K χ _ _
          (not_ne_iff.mp (fun h ↦ hq ((hcut q.2).1 h)))
      rw [hcz]
      change (0 : Module.End ℝ (TangentSpace I q.2.2)) ∈ _
      exact (hJ q.2.2).tames.zero_mem_compatibleCayleyBall
  obtain ⟨pair, hH, hJs, hEq, hFrozen⟩ :=
    exists_nativeCompatibleCayleyStripFamily σ hσ J hJ base C hCball hC
  refine ⟨K, χ, r, pair, hKI, hχ, hr, hcut, hH, hJs,
    fun q ↦ ⟨hCball q, hEq q⟩, fun q ↦ ?_, fun param q hq ↦ ?_⟩
  · apply hFrozen (0, q)
    change c (q, θ 0) = 0
    rw [show θ 0 = 0 from OpenPartialHomeomorph.univBall_apply_zero _ _]
    exact hcZero q
  · apply hFrozen (param, q)
    exact nativeRelativeHilbertCoefficient_zero_of_cutoff σ J i normalize K χ _ _
      (not_ne_iff.mp (fun h ↦ hq ((hcut q).1 h)))

end JainFirst.Native.Slice.Block.F3
