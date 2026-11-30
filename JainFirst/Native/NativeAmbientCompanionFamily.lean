module

public import JainFirst.Native.NativeCompatibleCayleyShiftNeighborhood
public import JainFirst.Native.NativeRelativeHilbertFamily
import all JainFirst.Native.NativeCompatibleDirections
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientEndomorphism

/-! A genuine smooth one-parameter realization of each constant ambient direction. -/

public noncomputable section

open Bundle Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Floer JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 170000

variable {E H M A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  (σ : SmoothTwoForm I M) (hσ : σ.IsNondegenerate) (J : SmoothAlmostComplexStructure I M)
  (i : M → A) (normalize : A → M)

local notation "Time" => (ℝ × M)
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I
local notation "EndAt" x:max => (TangentSpace I x →L[ℝ] TangentSpace I x)

def constantAmbientCayleyShift (χ : ℝ × A → ℝ) (B : A →L[ℝ] A) (b : ℝ)
    (q : Time) : EndAt q.2 :=
  nativeCompatibleDirection σ J q.2
    (spatialRestrictEndomorphism i normalize q.2 ((b * χ (q.1, i q.2)) • B))

omit [FiniteDimensional ℝ E] [CompactSpace M] in
theorem constantAmbientCayleyShift_eq_zero (χ : ℝ × A → ℝ) (B : A →L[ℝ] A) (b : ℝ)
    (q : Time) (hz : b * χ (q.1, i q.2) = 0) :
    constantAmbientCayleyShift σ J i normalize χ B b q = 0 := by
  ext v
  simp [constantAmbientCayleyShift, hz, nativeCompatibleDirection, nativeSymplecticSkewSum,
    spatialRestrictEndomorphism]

variable {U : Set A} (hU : IsOpen U) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
  (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U)
  (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)

omit [CompactSpace M] in
include hσ hU hi hN hdom hleft in
theorem contMDiff_constantAmbientCayleyShift
    (χ : ℝ × A → ℝ) (hχ : ContDiff ℝ ∞ χ) (B : A →L[ℝ] A) :
    ContMDiff (ModelWithCorners.prod Iₜ (𝓘(ℝ))) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : Time × ℝ ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ EndAt x) p.1.2
        (constantAmbientCayleyShift σ J i normalize χ B p.2 p.1)) := by
  have hx : ContMDiff (ModelWithCorners.prod Iₜ (𝓘(ℝ))) I ∞ (fun p : Time × ℝ ↦ p.1.2) :=
    contMDiff_snd.comp contMDiff_fst
  have ht : ContMDiff (ModelWithCorners.prod Iₜ (𝓘(ℝ))) 𝓘(ℝ) ∞ (fun p : Time × ℝ ↦ p.1.1) :=
    contMDiff_fst.comp contMDiff_fst
  have hq := ht.prodMk_space (hi.comp hx)
  have hscale : ContMDiff (ModelWithCorners.prod Iₜ (𝓘(ℝ))) 𝓘(ℝ, A →L[ℝ] A) ∞
      (fun p : Time × ℝ ↦ (p.2 * χ (p.1.1, i p.1.2)) • B) :=
    (contMDiff_snd.mul (hχ.contMDiff.comp hq)).smul
      (contMDiff_const (c := B))
  exact contMDiff_nativeCompatibleDirection_along σ J hσ hx
    (contMDiff_spatialRestrictEndomorphism_along i normalize hU hi hN hdom hleft hx hscale)

include hU hi hN hdom hleft in
/-- At a valid native Cayley field, every fixed ambient direction can be
realized by a jointly smooth actual compatible family on one small real
parameter ball. The same field is reached at zero and the original
Hamiltonian is retained. -/
theorem exists_nativeAmbientCompanionFamily
    (hJ : ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x))
    (base : StripData (I := I) (M := M) σ)
    (C₀ : ∀ q : ℝ × M, TangentSpace I q.2 →L[ℝ] TangentSpace I q.2)
    (hC₀ : ∀ q, (C₀ q).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2))
    (hSmooth₀ : ContMDiff Iₜ (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Time ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ EndAt x) q.2 (C₀ q)))
    (χ : ℝ × A → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hOff : ∀ q : Time, q.1 ∉ Icc (0 : ℝ) 1 → χ (q.1, i q.2) = 0)
    (B : A →L[ℝ] A) :
    ∃ r > (0 : ℝ), ∃ pair : ℝ → StripData (I := I) (M := M) σ,
      (∀ b, (pair b).hamiltonian = base.hamiltonian) ∧
      JointStripComplexSmooth (fun b ↦ (pair b).complexStructure) ∧
      ∀ (b : ℝ) (q : Time),
        (fun C : TangentSpace I q.2 →L[ℝ] TangentSpace I q.2 ↦
          C.toLinearMap ∈ (hσ.symplecticFormAt q.2).compatibleCayleyBall
            (J.almostComplexStructureAt q.2) ∧
          (pair b).complexStructure.tangentEndomorphism q =
            J.toEndomorphism q.2 * (1 + C) * Ring.inverse (1 - C))
          (C₀ q + constantAmbientCayleyShift σ J i normalize χ B
            ((OpenPartialHomeomorph.univBall (0 : ℝ) r) b) q) := by
  let C (q : Time × ℝ) := C₀ q.1 + constantAmbientCayleyShift σ J i normalize χ B q.2 q.1
  have hC : ContMDiff (ModelWithCorners.prod Iₜ (𝓘(ℝ))) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Time × ℝ ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ EndAt x) q.1.2 (C q)) :=
    (hSmooth₀.comp contMDiff_fst).add_sectionAlong
      (contMDiff_constantAmbientCayleyShift σ hσ J i normalize hU hi hN hdom hleft χ hχ B)
  have hInv : σ.Invariant J := σ.invariant_iff.2 (fun x v w ↦ by
    simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      ContinuousLinearMap.coe_coe] using (hJ x).invariant_apply v w)
  have hCompat (q : Time × ℝ) : (C q).toLinearMap ∈
      (hσ.symplecticFormAt q.1.2).compatibleTangentSpace (J.almostComplexStructureAt q.1.2) := by
    obtain ⟨hB, hSelf⟩ := SymplecticForm.mem_compatibleCayleyBall.1 (hC₀ q.1)
    have hAnti := AlmostComplexStructure.mem_tangentSpace.2
      (eq_neg_iff_add_eq_zero.1 (SymplecticForm.mem_cayleyBall.1 hB).1)
    have hC₀comp := (SymplecticForm.mem_compatibleTangentSpace_iff_isSelfAdjoint hAnti).2 hSelf
    exact Submodule.add_mem _ hC₀comp (nativeCompatibleDirection_mem σ J hσ hInv _ _)
  have hBase (q : Time) : C (q, 0) = C₀ q := by
    change C₀ q + constantAmbientCayleyShift σ J i normalize χ B 0 q = C₀ q
    rw [constantAmbientCayleyShift_eq_zero σ J i normalize χ B 0 q (zero_mul _), add_zero]
  obtain ⟨r, hr, hSmall⟩ := exists_nativeCompatibleCayleyNeighborhood_at_valid_base σ J hσ
    (contMDiff_snd : ContMDiff Iₜ I ∞ (Prod.snd : Time → M))
    (isCompact_Icc.prod isCompact_univ : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)))
    C hC (fun q _ ↦ by rw [hBase]; exact hC₀ q) hCompat
  let θ := OpenPartialHomeomorph.univBall (0 : ℝ) r
  have hθ : ContDiff ℝ ∞ θ := OpenPartialHomeomorph.contDiff_univBall
  have hθr (b : ℝ) : θ b ∈ ball (0 : ℝ) r := by
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    apply θ.map_source
    rw [show θ.source = univ from OpenPartialHomeomorph.univBall_source ..]
    exact mem_univ _
  let C' (q : ℝ × Time) := C (q.2, θ q.1)
  have hC' : ContMDiff (ModelWithCorners.prod (𝓘(ℝ)) Iₜ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℝ × Time ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ EndAt x) q.2.2 (C' q)) :=
    hC.comp (contMDiff_snd.prodMk (hθ.contMDiff.comp contMDiff_fst))
  have hBall (q : ℝ × Time) : (C' q).toLinearMap ∈
      (hσ.symplecticFormAt q.2.2).compatibleCayleyBall (J.almostComplexStructureAt q.2.2) := by
    by_cases hq : q.2.1 ∈ Icc (0 : ℝ) 1
    · exact hSmall q.2 ⟨hq, mem_univ _⟩ (θ q.1) (hθr q.1)
    · have hZero : C' q = C₀ q.2 := by
        change C₀ q.2 + constantAmbientCayleyShift σ J i normalize χ B (θ q.1) q.2 = C₀ q.2
        rw [constantAmbientCayleyShift_eq_zero σ J i normalize χ B _ _
          (by rw [hOff q.2 hq, mul_zero]), add_zero]
      rw [hZero]
      exact hC₀ q.2
  obtain ⟨pair, hH, hSmooth, hEq, _⟩ :=
    exists_nativeCompatibleCayleyStripFamily σ hσ J hJ base C' hBall hC'
  exact ⟨r, hr, pair, hH, hSmooth, fun b q ↦ ⟨hBall (b, q), hEq (b, q)⟩⟩

end JainFirst.Native.Slice.Block.F3
