module

public import JainFirst.Native.NativeKleinCayleyCompatibility
public import JainFirst.Native.NativeCompatibleCayleyShiftNeighborhood
public import JainFirst.Native.CompatibleCayleyTangentCoordinates
public import JainFirst.Analysis.SmoothHilbertParameterBall
import all JainFirst.Native.NativeCompatibleCayleyFamily
import all JainFirst.Native.CompatibleCayleyTangentCoordinates
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Actual compatible families from four-companion directions

The family below is a family of native strip data, with the original
Hamiltonian. Its compatible Cayley coefficient is the prescribed valid base
plus a scalar multiple of the explicit four-companion field. Both symmetry
laws and all frozen values hold for every member. A single parameter
direction realizes the stated coefficient at every target-time point.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

private theorem compatibleCayleyFormula_signed
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] E) (s : ℝ) (A A' C C' : E →L[ℝ] E)
    (hA : ∀ v, A' (e v) = s • e (A v))
    (hC : ∀ v, C' (e v) = e (C v)) (v : E) :
    compatibleCayleyFormula A' C' (e v) = s • e (compatibleCayleyFormula A C v) := by
  let R := e.conjContinuousAlgEquiv
  have hAA : A' = s • R A := by
    ext w
    simpa only [R, smul_apply,
      ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, e.apply_symm_apply]
      using hA (e.symm w)
  have hCC : C' = R C := by
    ext w
    simpa only [R, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, e.apply_symm_apply]
      using hC (e.symm w)
  have hFormula : compatibleCayleyFormula A' C' = s • R (compatibleCayleyFormula A C) := by
    rw [hAA, hCC]
    simp only [compatibleCayleyFormula, map_mul, map_add, map_one, map_sub,
      map_ringInverse, smul_mul_assoc]
  rw [hFormula, smul_apply,
    ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, e.symm_apply_apply]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "End" => E →L[ℝ] E
local notation "Time" => ℝ × M
local notation "EndAt" x:max => TangentSpace I x →L[ℝ] TangentSpace I x
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I

omit [FiniteDimensional ℝ E] in
/-- The literal native Cayley formula has the required signed symmetry
whenever its coefficient is invariant under differential pullback. -/
theorem nativeCayleyFormula_symmetry (g : NativeCompatibleInvolution σ J)
    (C : ∀ q : Time, EndAt q.2) (hC : nativeEndPullback g.map C = C)
    (q : Time) (v : TangentSpace I q.2) :
    compatibleCayleyFormula (show End from J.toEndomorphism (g.map q.2)) (C (q.1, g.map q.2))
        (mfderiv I I g.map q.2 v) =
      g.sign • mfderiv I I g.map q.2
        (compatibleCayleyFormula (show End from J.toEndomorphism q.2) (C q) v) := by
  have hInv : (show End from mfderiv I I g.map q.2).IsInvertible :=
    g.map.isInvertible_mfderiv (x := q.2) (by simp)
  obtain ⟨e, he⟩ := hInv
  have heval (w : E) : e w = mfderiv I I g.map q.2 w :=
    congrArg (fun L : E →L[ℝ] E ↦ L w) he
  have hA (w : E) : J.toEndomorphism (g.map q.2) (e w) =
      g.sign • e (J.toEndomorphism q.2 w) := by
    rw [heval, heval]
    exact g.complex q.2 w
  have hB (w : E) : C (q.1, g.map q.2) (e w) = e (C q w) := by
    rw [heval, heval]
    have h := mfderiv_nativeEndPullback g.map C q w
    rw [congrFun hC q] at h
    exact h.symm
  have hh := compatibleCayleyFormula_signed e g.sign
    (show End from J.toEndomorphism q.2) (show End from J.toEndomorphism (g.map q.2))
    (C q) (C (q.1, g.map q.2)) hA hB v
  simpa only [heval] using hh

/-- Any smooth compatible native direction, supported at interior strip
times, has a genuine compatible one-parameter realization at every valid
Cayley base. -/
theorem exists_nativeCayleyDirectionFamily [CompactSpace M]
    (hσ : σ.IsNondegenerate)
    (hJ : ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x))
    (base : StripData (I := I) (M := M) σ)
    (C₀ X : ∀ q : Time, EndAt q.2)
    (hC₀ : ∀ q, (C₀ q).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2))
    (hSmooth₀ : ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.2 (C₀ q)))
    (hX : ∀ q, (X q).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleTangentSpace (J.almostComplexStructureAt q.2))
    (hSmoothX : ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.2 (X q)))
    (hOff : ∀ q : Time, q.1 ∉ Icc (0 : ℝ) 1 → X q = 0) :
    ∃ r > (0 : ℝ), ∃ pair : ℝ → StripData (I := I) (M := M) σ,
      (∀ b, (pair b).hamiltonian = base.hamiltonian) ∧
      JointStripComplexSmooth (fun b ↦ (pair b).complexStructure) ∧
      ∀ (b : ℝ) (q : Time),
        (fun C : EndAt q.2 ↦
          C.toLinearMap ∈ (hσ.symplecticFormAt q.2).compatibleCayleyBall
            (J.almostComplexStructureAt q.2) ∧
          (pair b).complexStructure.tangentEndomorphism q =
            J.toEndomorphism q.2 * (1 + C) * Ring.inverse (1 - C))
          (C₀ q + ((OpenPartialHomeomorph.univBall (0 : ℝ) r) b) • X q) := by
  let C (q : Time × ℝ) : EndAt q.1.2 := C₀ q.1 + q.2 • X q.1
  have hC : ContMDiff (ModelWithCorners.prod Iₜ (𝓘(ℝ))) (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time × ℝ ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.1.2 (C q)) :=
    (hSmooth₀.comp contMDiff_fst).add_sectionAlong
      (contMDiff_snd.smul_totalSpace (hSmoothX.comp contMDiff_fst))
  have hCompat (q : Time × ℝ) : (C q).toLinearMap ∈
      (hσ.symplecticFormAt q.1.2).compatibleTangentSpace (J.almostComplexStructureAt q.1.2) := by
    obtain ⟨hB, hSelf⟩ := SymplecticForm.mem_compatibleCayleyBall.1 (hC₀ q.1)
    have hAnti := AlmostComplexStructure.mem_tangentSpace.2
      (eq_neg_iff_add_eq_zero.1 (SymplecticForm.mem_cayleyBall.1 hB).1)
    have hBase := (SymplecticForm.mem_compatibleTangentSpace_iff_isSelfAdjoint hAnti).2 hSelf
    exact Submodule.add_mem _ hBase (Submodule.smul_mem _ q.2 (hX q.1))
  obtain ⟨r, hr, hSmall⟩ := exists_nativeCompatibleCayleyNeighborhood_at_valid_base σ J hσ
    (contMDiff_snd : ContMDiff Iₜ I ∞ (Prod.snd : Time → M))
    (isCompact_Icc.prod isCompact_univ : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)))
    C hC (fun q _ ↦ by simpa only [C, zero_smul, add_zero] using hC₀ q) hCompat
  let θ := OpenPartialHomeomorph.univBall (0 : ℝ) r
  have hθ : ContDiff ℝ ∞ θ := OpenPartialHomeomorph.contDiff_univBall
  have hθr (b : ℝ) : θ b ∈ ball (0 : ℝ) r := by
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact θ.map_source (by rw [show θ.source = univ from OpenPartialHomeomorph.univBall_source ..]; trivial)
  let C' (q : ℝ × Time) : EndAt q.2.2 := C (q.2, θ q.1)
  have hC' : ContMDiff (ModelWithCorners.prod (𝓘(ℝ)) Iₜ) (I.prod 𝓘(ℝ, End)) ∞
      (fun q : ℝ × Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.2.2 (C' q)) :=
    hC.comp (contMDiff_snd.prodMk (hθ.contMDiff.comp contMDiff_fst))
  have hBall (q : ℝ × Time) : (C' q).toLinearMap ∈
      (hσ.symplecticFormAt q.2.2).compatibleCayleyBall (J.almostComplexStructureAt q.2.2) := by
    by_cases hq : q.2.1 ∈ Icc (0 : ℝ) 1
    · exact hSmall q.2 ⟨hq, mem_univ _⟩ (θ q.1) (hθr q.1)
    · simpa only [C', C, hOff q.2 hq, smul_zero, add_zero] using hC₀ q.2
  obtain ⟨pair, hH, hSmooth, hEq, _⟩ :=
    exists_nativeCompatibleCayleyStripFamily σ hσ J hJ base C' hBall hC'
  exact ⟨r, hr, pair, hH, hSmooth, fun b q ↦ ⟨hBall (b, q), hEq (b, q)⟩⟩

/-- The genuine parameter derivative reads the exact native coefficient.
The same scalar parameter normalization works at every target-time point. -/
theorem fderiv_nativeCayleyDirection_family
    (hσ : σ.IsNondegenerate) (q : Time) (C₀ X : EndAt q.2)
    (h₀ : C₀.toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2))
    {r : ℝ} (d : ℝ) (hd : fderiv ℝ (OpenPartialHomeomorph.univBall (0 : ℝ) r) 0 d = 1)
    (pair : ℝ → StripData (I := I) (M := M) σ)
    (hExact : ∀ b, (show End from (pair b).complexStructure.tangentEndomorphism q) =
      compatibleCayleyFormula (show End from J.toEndomorphism q.2)
        (C₀ + ((OpenPartialHomeomorph.univBall (0 : ℝ) r) b) • X)) :
    DifferentiableAt ℝ (fun b ↦ (show End from (pair b).complexStructure.tangentEndomorphism q)) 0 ∧
      fderiv ℝ (fun b ↦ (show End from (pair b).complexStructure.tangentEndomorphism q)) 0 d =
        fderiv ℝ (compatibleCayleyFormula (show End from J.toEndomorphism q.2)) C₀ X := by
  let θ := OpenPartialHomeomorph.univBall (0 : ℝ) r
  let C (b : ℝ) : End := C₀ + θ b • X
  let read := (1 : ℝ →L[ℝ] ℝ).smulRight (show End from X)
  have hθ : DifferentiableAt ℝ θ 0 :=
    (show ContDiff ℝ 1 θ from OpenPartialHomeomorph.contDiff_univBall).differentiable one_ne_zero 0
  have hC₀ : C 0 = C₀ := by simp only [C, θ, OpenPartialHomeomorph.univBall_apply_zero, zero_smul, add_zero]
  have hCd : HasFDerivAt C (read.comp (fderiv ℝ θ 0)) 0 :=
    ((read.hasFDerivAt.comp 0 hθ.hasFDerivAt).const_add (show End from C₀))
  have hu : IsUnit (1 - (show End from C₀)) := by
    let _ : NormedAddCommGroup (TangentSpace I q.2) := cayleyTangentNorm q.2
    let _ : NormedSpace ℝ (TangentSpace I q.2) := inferInstanceAs (NormedSpace ℝ E)
    let _ : FiniteDimensional ℝ (TangentSpace I q.2) := inferInstanceAs (FiniteDimensional ℝ E)
    exact SymplecticForm.isUnit_one_sub_of_toLinearMap_mem_cayleyBall
      (SymplecticForm.compatibleCayleyBall_subset_cayleyBall h₀)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hF : DifferentiableAt ℝ (compatibleCayleyFormula (show End from J.toEndomorphism q.2)) (C 0) := by
    rw [hC₀]
    have hFormula := SymplecticForm.contMDiffAt_mul_one_add_ringInverse (I := 𝓘(ℝ, End))
      (n := 1) (A := fun _ ↦ (show End from J.toEndomorphism q.2)) (C := id)
      contMDiffAt_const contMDiffAt_id hu
    exact hFormula.contDiffAt.differentiableAt one_ne_zero
  have hv := (hF.hasFDerivAt.comp 0 hCd).congr_of_eventuallyEq (Eventually.of_forall hExact)
  have he := DFunLike.congr_fun hv.fderiv d
  change _ = fderiv ℝ (compatibleCayleyFormula (show End from J.toEndomorphism q.2)) (C 0)
    (read (fderiv ℝ θ 0 d)) at he
  rw [hC₀, show fderiv ℝ θ 0 d = 1 from hd] at he
  exact ⟨hv.differentiableAt, by simpa only [read, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, one_smul] using he⟩

end JainFirst.Native.Slice.Block.F3
