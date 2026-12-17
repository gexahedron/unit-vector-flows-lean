module

public import JainFirst.Pairwise.TrineKleinPerturbations
public import JainFirst.Pairwise.TrineSpatialResidualDomain
public import JainFirst.Native.NativeRelativeHilbertFamily
import all JainFirst.Pairwise.TrineKleinPerturbations
import all JainFirst.Native.NativeRelativeHilbertFamily
import all JainFirst.Native.NativeCompatibleCayleyFamily

/-!
# Symmetric native families on the existing Hilbert parameter space

The original complete separable Hilbert space is retained. Its native
coefficient map is summed over the four companions before applying the
compatible Cayley chart. No invariant subspace or new completion is used.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "End" => E →L[ℝ] E
local notation "Time" => ℝ × M
local notation "EndAt" x:max => TangentSpace I x →L[ℝ] TangentSpace I x
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I

section ParameterPullback

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

local notation "Iλ" => 𝓘(ℝ, Λ)

/-- Native pullback preserves joint smoothness in an arbitrary normed
parameter, time, and target point. -/
theorem contMDiff_nativeEndPullback_parameter
    (g : M ≃ₘ⟮I, I⟯ M) (C : Λ → ∀ q : Time, EndAt q.2)
    (hC : ContMDiff ((Iλ).prod Iₜ) (I.prod 𝓘(ℝ, End)) ∞
      (fun p : Λ × Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) p.2.2 (C p.1 p.2))) :
    ContMDiff ((Iλ).prod Iₜ) (I.prod 𝓘(ℝ, End)) ∞
      (fun p : Λ × Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) p.2.2
        (nativeEndPullback g (C p.1) p.2)) := by
  let Z : ∀ q : (Λ × ℝ) × M, EndAt q.2 := fun q ↦ C q.1.1 (q.1.2, q.2)
  have hZ : ContMDiff (((Iλ).prod (𝓘(ℝ))).prod I) (I.prod 𝓘(ℝ, End)) ∞
      (fun q : (Λ × ℝ) × M ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.2 (Z q)) :=
    hC.comp ((contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))
  have hZ' := (TauCeti.contMDiff_hom_bundle_prod_iff Z).1 hZ
  have ht := g.contMDiff.contMDiff_tangentMap (m := (∞ : ℕ∞ω)) (by simp)
  have hti := g.symm.contMDiff.contMDiff_tangentMap (m := (∞ : ℕ∞ω)) (by simp)
  have hPull : ContMDiff (((Iλ).prod (𝓘(ℝ))).prod I) (I.prod 𝓘(ℝ, End)) ∞
      (fun q : (Λ × ℝ) × M ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.2
        (nativeEndPullback g (C q.1.1) (q.1.2, q.2))) := by
    rw [TauCeti.contMDiff_hom_bundle_prod_iff]
    refine (hti.comp (hZ'.comp (contMDiff_fst.prodMk
      (ht.comp contMDiff_snd)))).congr fun p ↦ ?_
    exact (g.tangentMap_symm_mk (by simp) p.2.proj _).symm
  exact hPull.comp ((contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
    (contMDiff_snd.comp contMDiff_snd))

/-- A finite companion sum retains the same jointly smooth parameter map. -/
theorem contMDiff_nativeKleinSum_parameter
    (g h : M ≃ₘ⟮I, I⟯ M) (C : Λ → ∀ q : Time, EndAt q.2)
    (hC : ContMDiff ((Iλ).prod Iₜ) (I.prod 𝓘(ℝ, End)) ∞
      (fun p : Λ × Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) p.2.2 (C p.1 p.2))) :
    ContMDiff ((Iλ).prod Iₜ) (I.prod 𝓘(ℝ, End)) ∞
      (fun p : Λ × Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) p.2.2
        (nativeKleinSum g h (C p.1) p.2)) := by
  have hg := contMDiff_nativeEndPullback_parameter g C hC
  have hh := contMDiff_nativeEndPullback_parameter h C hC
  have hgh := contMDiff_nativeEndPullback_parameter g (fun b ↦ nativeEndPullback h (C b)) hh
  exact ((hC.add_sectionAlong hg).add_sectionAlong hh).add_sectionAlong hgh

end ParameterPullback

variable {Λ : Type} [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]
  [CompactSpace M] {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "Iλ" => 𝓘(ℝ, Λ)

/-- A smooth compatible coefficient map on an inner-product parameter space
gives an actual family at every valid base. A single parameter ball works
at all target points and all strip times. -/
theorem exists_nativeCayleyParameterFamily
    (hσ : σ.IsNondegenerate)
    (hJ : ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x))
    (base : StripData (I := I) (M := M) σ)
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
    (hOff : ∀ b (q : Time), q.1 ∉ Icc (0 : ℝ) 1 → X b q = 0) :
    ∃ r > (0 : ℝ), ∃ pair : Λ → StripData (I := I) (M := M) σ,
      (∀ b, (pair b).hamiltonian = base.hamiltonian) ∧
      JointStripComplexSmooth (fun b ↦ (pair b).complexStructure) ∧
      ∀ (b : Λ) (q : Time),
        (fun C : EndAt q.2 ↦
          C.toLinearMap ∈ (hσ.symplecticFormAt q.2).compatibleCayleyBall
            (J.almostComplexStructureAt q.2) ∧
          (pair b).complexStructure.tangentEndomorphism q =
            compatibleCayleyFormula (show End from J.toEndomorphism q.2) C)
          (C₀ q + X ((OpenPartialHomeomorph.univBall (0 : Λ) r) b) q) := by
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
    (isCompact_Icc.prod isCompact_univ : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)))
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
    by_cases hq : q.2.1 ∈ Icc (0 : ℝ) 1
    · exact hSmall q.2 ⟨hq, mem_univ _⟩ (θ q.1) (hθr q.1)
    · simpa only [C', C, hOff _ q.2 hq, add_zero] using hC₀ q.2
  obtain ⟨pair, hH, hSmooth, hEq, _⟩ :=
    exists_nativeCompatibleCayleyStripFamily σ hσ J hJ base C' hBall hC'
  exact ⟨r, hr, pair, hH, hSmooth, fun b q ↦ ⟨hBall (b, q), hEq (b, q)⟩⟩

end JainFirst.Native.Slice.Block.F3

namespace JainFirst.Pairwise.TrineAmbient

open JainFirst.Analysis Floer Floer.V4 Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 170000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I₃
local notation "Time" => ℝ × TrineProduct
local notation "Ambient" => Fin 3 → Vec3
local notation "End" => TrineArcFibre →L[ℝ] TrineArcFibre
local notation "EndAt" x:max => TangentSpace I₃ x →L[ℝ] TangentSpace I₃ x
local notation "J₀" => triangleProductStructure
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "Λ" => HilbertParameters

/-- The original ambient Hilbert dictionary, restricted and projected to
native compatible fields, then summed over the actual four companions. -/
def trineKleinHilbertCoefficient (K : Compacts (ℝ × Ambient)) (χ : ℝ × Ambient → ℝ)
    (b : Λ) : ∀ q : Time, EndAt q.2 :=
  trineKleinCayleySum (nativeRelativeHilbertCoefficient trineProductForm J₀
    trineSpatialInclusion trineSpatialNormalize K χ b)

/-- The same Hilbert parameter space has an actual jointly smooth symmetric
family at every valid invariant Cayley base. All values outside the invariant
free region are exactly those of the original base. -/
theorem exists_trineKleinHilbertFamily
    (base : StripData trineProductForm) (C₀ : ∀ q : Time, EndAt q.2)
    (hC₀ : ∀ q, (C₀ q).toLinearMap ∈
      ((hσ).symplecticFormAt q.2).compatibleCayleyBall ((J₀).almostComplexStructureAt q.2))
    (hSmooth₀ : ContMDiff Iₜ ((I₃).prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : TrineProduct ↦ EndAt x) q.2 (C₀ q)))
    (hBase : ∀ q : Time, base.complexStructure.tangentEndomorphism q =
      compatibleCayleyFormula (show End from (J₀).toEndomorphism q.2) (C₀ q))
    (hC₀ρ : nativeEndPullback ambientAntipodeDiffeomorph C₀ = C₀)
    (hC₀P : nativeEndPullback swapLast C₀ = C₀)
    {O : Set Time} (hO : IsOpen O) (hOt : O ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hOρ : ∀ q : Time, (q.1, ambientAntipode q.2) ∈ O ↔ q ∈ O)
    (hOP : ∀ q : Time, (q.1, swapLast q.2) ∈ O ↔ q ∈ O) :
    ∃ (K : Compacts (ℝ × Ambient)) (χ : ℝ × Ambient → ℝ) (r : ℝ)
      (pair : Λ → StripData trineProductForm),
      Icc (0 : ℝ) 1 ×ˢ range trineSpatialInclusion ⊆ interior (K : Set (ℝ × Ambient)) ∧
      ContDiff ℝ ∞ χ ∧ 0 < r ∧
      (∀ q : Time, χ (q.1, trineSpatialInclusion q.2) ≠ 0 ↔ q ∈ O) ∧
      (∀ b, (pair b).hamiltonian = base.hamiltonian) ∧
      JointStripComplexSmooth (fun b ↦ (pair b).complexStructure) ∧
      (∀ (b : Λ) (q : Time),
        (fun C : EndAt q.2 ↦
          C.toLinearMap ∈ ((hσ).symplecticFormAt q.2).compatibleCayleyBall
            ((J₀).almostComplexStructureAt q.2) ∧
          (pair b).complexStructure.tangentEndomorphism q =
            compatibleCayleyFormula (show End from (J₀).toEndomorphism q.2) C)
          (C₀ q + trineKleinHilbertCoefficient K χ
            ((OpenPartialHomeomorph.univBall (0 : Λ) r) b) q)) ∧
      (∀ q : Time, (pair 0).complexStructure.tangentEndomorphism q =
        base.complexStructure.tangentEndomorphism q) ∧
      (∀ (b : Λ) (q : Time), q ∉ O →
        (pair b).complexStructure.tangentEndomorphism q = base.complexStructure.tangentEndomorphism q) ∧
      (∀ (b : Λ) (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
        (pair b).complexStructure.tangentEndomorphism (t, ambientAntipode p)
          (mfderiv I₃ I₃ ambientAntipode p v) =
            -mfderiv I₃ I₃ ambientAntipode p ((pair b).complexStructure.tangentEndomorphism (t, p) v)) ∧
      ∀ (b : Λ) (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
        (pair b).complexStructure.tangentEndomorphism (t, swapLast p)
          (mfderiv I₃ I₃ swapLast p v) =
            mfderiv I₃ I₃ swapLast p ((pair b).complexStructure.tangentEndomorphism (t, p) v) := by
  obtain ⟨K, χ, _, _, hKI, hχ, _, hcut, _, _, _, _, _⟩ :=
    exists_nativeRelativeHilbertFamily trineProductForm hσ J₀
      trineSpatialInclusion trineSpatialNormalize
      (sphereProductAmbientOpen (Fin 3)).isOpen contMDiff_trineSpatialInclusion
      contMDiffOn_trineSpatialNormalize (fun p _ ↦ trineSpatialInclusion_mem_ambientOpen p)
      trineSpatialNormalize_inclusion triangleProductStructure_compatible.compatibleAt base hO hOt
  let raw := nativeRelativeHilbertCoefficient trineProductForm J₀
    trineSpatialInclusion trineSpatialNormalize K χ
  let X := trineKleinHilbertCoefficient K χ
  have hRawSmooth := contMDiff_nativeRelativeHilbertCoefficient trineProductForm hσ J₀
    trineSpatialInclusion trineSpatialNormalize
    (sphereProductAmbientOpen (Fin 3)).isOpen contMDiff_trineSpatialInclusion
    contMDiffOn_trineSpatialNormalize (fun p _ ↦ trineSpatialInclusion_mem_ambientOpen p)
    trineSpatialNormalize_inclusion K χ hχ
  have hXSmooth := contMDiff_nativeKleinSum_parameter ambientAntipodeDiffeomorph swapLast raw hRawSmooth
  have hXCompat (b : Λ) (q : Time) : (X b q).toLinearMap ∈
      ((hσ).symplecticFormAt q.2).compatibleTangentSpace ((J₀).almostComplexStructureAt q.2) := by
    apply nativeKleinSum_mem_compatible hσ trineAntipodalCayleyInvolution trineSwapCayleyInvolution (raw b)
    intro p
    exact nativeCompatibleDirection_mem trineProductForm J₀ hσ
      triangleProductStructure_compatible.invariant p.2 _
  have hXZero (q : Time) : X 0 q = 0 := by
    have he : raw 0 = 0 := funext (nativeRelativeHilbertCoefficient_zero_parameter
      trineProductForm J₀ trineSpatialInclusion trineSpatialNormalize K χ)
    change nativeKleinSum ambientAntipodeDiffeomorph swapLast (raw 0) q = 0
    rw [he]
    simp only [nativeKleinSum, nativeEndPullback_zero, add_zero, Pi.zero_apply]
  have hXOff (b : Λ) (q : Time) (hq : q ∉ O) : X b q = 0 := by
    apply nativeKleinSum_zero_on_invariant ambientAntipodeDiffeomorph swapLast Oᶜ
      (fun p hp h ↦ hp ((hOρ p).mp h)) (fun p hp h ↦ hp ((hOP p).mp h)) (raw b)
      (fun p hp ↦ nativeRelativeHilbertCoefficient_zero_of_cutoff trineProductForm J₀
        trineSpatialInclusion trineSpatialNormalize K χ b p
          (not_ne_iff.mp (fun h ↦ hp ((hcut p).mp h)))) q hq
  obtain ⟨r, hr, pair, hH, hJs, hCoeff⟩ :=
    exists_nativeCayleyParameterFamily hσ triangleProductStructure_compatible.compatibleAt
      base C₀ X hC₀ hSmooth₀ hXCompat hXSmooth hXZero
        (fun b q hq ↦ hXOff b q (fun h ↦ hq (Ioo_subset_Icc_self (hOt h).1)))
  let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
  have hEq (b : Λ) (q : Time) : (pair b).complexStructure.tangentEndomorphism q =
      compatibleCayleyFormula (show End from (J₀).toEndomorphism q.2) (C₀ q + X (θ b) q) :=
    (hCoeff b q).2
  refine ⟨K, χ, r, pair, hKI, hχ, hr, hcut, hH, hJs, hCoeff, ?_, ?_, ?_, ?_⟩
  · intro q
    rw [hEq, show θ 0 = 0 from OpenPartialHomeomorph.univBall_apply_zero _ _, hXZero, add_zero, hBase]
  · intro b q hq
    rw [hEq, hXOff _ q hq, add_zero, hBase]
  · intro b t p v
    have hInv : nativeEndPullback ambientAntipodeDiffeomorph (C₀ + X (θ b)) = C₀ + X (θ b) := by
      rw [nativeEndPullback_add, hC₀ρ]
      congr 1
      exact nativeKleinSum_invariant_left ambientAntipodeDiffeomorph swapLast ambientAntipode_twice (raw (θ b))
    rw [hEq, hEq]
    generalize hZ : X (θ b) = Z at hInv ⊢
    change (show TrineArcFibre from _) = (show TrineArcFibre from _)
    have hh := nativeCayleyFormula_symmetry (E := TrineArcFibre) trineAntipodalCayleyInvolution
      (C₀ + Z) hInv (t, p) v
    simp only [trineAntipodalCayleyInvolution, Pi.add_apply, neg_one_smul] at hh
    convert hh using 1 <;> rfl
  · intro b t p v
    have hInv : nativeEndPullback swapLast (C₀ + X (θ b)) = C₀ + X (θ b) := by
      rw [nativeEndPullback_add, hC₀P]
      congr 1
      exact nativeKleinSum_invariant_right ambientAntipodeDiffeomorph swapLast swapLast_twice
        trineCayleyInvolutions_commute (raw (θ b))
    rw [hEq, hEq]
    generalize hZ : X (θ b) = Z at hInv ⊢
    change (show TrineArcFibre from _) = (show TrineArcFibre from _)
    have hh := nativeCayleyFormula_symmetry (E := TrineArcFibre) trineSwapCayleyInvolution
      (C₀ + Z) hInv (t, p) v
    simp only [trineSwapCayleyInvolution, Pi.add_apply, one_smul] at hh
    convert hh using 1

end JainFirst.Pairwise.TrineAmbient
