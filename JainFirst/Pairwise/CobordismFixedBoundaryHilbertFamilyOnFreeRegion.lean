module

public import JainFirst.Pairwise.CobordismFixedBoundaryHilbertFamilyFromBase
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import all JainFirst.Native.NativeRelativeHilbertFamily
import all JainFirst.Native.NativeCompatibleDirections

/-! One compatible family active throughout a relatively compact free region,
with literal pointwise freezing on its complement. -/

public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 180000

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  (σ : SmoothTwoForm I M) (hσ : σ.IsNondegenerate)
  (i : M → A) (normalize : A → M)

local notation "Λ" => HilbertParameters
local notation "Time" => ℝ × M
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I
local notation "End" => E →L[ℝ] E
local notation "EndAt" x:max => TangentSpace I x →L[ℝ] TangentSpace I x

/-- If the free region has compact closure, one actual Hilbert family has
a cutoff nonzero at every point of that region and zero everywhere else.
No compact family of maps or finite list of visits is required. Boundary
values are frozen pointwise even where the support closure reaches them. -/
theorem exists_nativeRelativeHilbertFamily_of_relativelyCompactFreeRegion
    {U : Set A} (hU : IsOpen U) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (hiClosed : IsClosedEmbedding i)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (base : StripData (I := I) (M := M) σ)
    {O : Set Time} (hO : IsOpen O) (hOC : IsCompact (closure O)) :
    let J := base.complexStructure.freezeSmooth 0
    ∃ (C₀ : ∀ q : Time, EndAt q.2)
      (D : Compacts (ℝ × A)) (χ : ℝ × A → ℝ) (S : Set Time)
      (r : ℝ) (family : Λ → StripData σ),
      (∀ q, (C₀ q).toLinearMap ∈
        (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2)) ∧
      (∀ q : Time, base.complexStructure.tangentEndomorphism q =
        compatibleCayleyFormula (show End from J.toEndomorphism q.2) (C₀ q)) ∧
      ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc (0 : ℝ) 1 ∧
      (∀ q : Time, χ (q.1, i q.2) ≠ 0 ↔ q ∈ O) ∧
      tsupport χ ⊆ interior (D : Set (ℝ × A)) ∧ IsCompact S ∧ 0 < r ∧
      (∀ a, (family a).hamiltonian = base.hamiltonian) ∧
      JointStripComplexSmooth (fun a ↦ (family a).complexStructure) ∧
      (∀ a (q : Time),
        (fun C : EndAt q.2 ↦
          C.toLinearMap ∈ (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2) ∧
          (family a).complexStructure.tangentEndomorphism q =
            compatibleCayleyFormula (show End from J.toEndomorphism q.2) C)
          (C₀ q + nativeRelativeHilbertCoefficient σ J i normalize D χ
            ((OpenPartialHomeomorph.univBall (0 : Λ) r) a) q)) ∧
      ∀ a q, (a = 0 ∨ q ∉ O) →
        (family a).complexStructure.tangentEndomorphism q = base.complexStructure.tangentEndomorphism q := by
  let J := base.complexStructure.freezeSmooth 0
  obtain ⟨hJ,C₀,hC₀,hSmooth₀,hBase⟩ := exists_nativeCayleyBaseField_of_stripData hσ base
  let e (q : Time) : ℝ × A := (q.1, i q.2)
  have he : IsClosedEmbedding e := IsClosedEmbedding.id.prodMap hiClosed
  let read (p : ℝ × A) : Time := (p.1, normalize p.2)
  let V₀ := (univ : Set ℝ) ×ˢ U ∩ read ⁻¹' O
  have hRead : ContinuousOn read (univ ×ˢ U) :=
    continuous_fst.continuousOn.prodMk
      (hN.continuousOn.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2))
  have hV₀ : IsOpen V₀ := hRead.isOpen_inter_preimage (isOpen_univ.prod hU) hO
  obtain ⟨R, hR⟩ := ((hOC.image he.continuous).isBounded.subset_closedBall (0 : ℝ × A))
  let V := V₀ ∩ ball (0 : ℝ × A) (R+1)
  have hV : IsOpen V := hV₀.inter isOpen_ball
  have heV (q : Time) : e q ∈ V ↔ q ∈ O := by
    constructor
    · intro h
      have hh := h.1.2
      change (q.1, normalize (i q.2)) ∈ O at hh
      rwa [hleft] at hh
    · intro hq
      have hb := hR (show e q ∈ e '' closure O from ⟨q,subset_closure hq,rfl⟩)
      refine ⟨⟨⟨mem_univ _,hdom (mem_univ _)⟩, ?_⟩, closedBall_subset_ball (by linarith) hb⟩
      change (q.1, normalize (i q.2)) ∈ O
      rwa [hleft]
  obtain ⟨χ,hSupport,hχ,hχRange⟩ := hV.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hχ' : ContDiff ℝ ∞ χ := hχ
  have hχC : IsCompact (tsupport χ) := by
    rw [tsupport, hSupport]
    exact (isCompact_closedBall (0 : ℝ × A) (R+1)).of_isClosed_subset isClosed_closure
      (closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall)
  obtain ⟨D₀,hD₀,hD⟩ := exists_compact_superset hχC
  let D : Compacts (ℝ × A) := ⟨D₀,hD₀⟩
  let S : Set Time := e ⁻¹' tsupport χ
  have hS : IsCompact S := he.isCompact_preimage hχC
  have hActive (q : Time) : χ (q.1, i q.2) ≠ 0 ↔ q ∈ O := by
    change e q ∈ Function.support χ ↔ q ∈ O
    rw [hSupport, heV]
  let X (a : Λ) (q : Time) := nativeRelativeHilbertCoefficient σ J i normalize D χ a q
  have hInv : σ.Invariant J := σ.invariant_iff.2 (fun x v w ↦ by
    simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      ContinuousLinearMap.coe_coe] using (hJ x).invariant_apply v w)
  have hX (a : Λ) (q : Time) : (X a q).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleTangentSpace (J.almostComplexStructureAt q.2) :=
    nativeCompatibleDirection_mem σ J hσ hInv _ _
  have hZero (q : Time) : X 0 q = 0 :=
    nativeRelativeHilbertCoefficient_zero_parameter σ J i normalize D χ q
  have hOff (a : Λ) (q : Time) (hq : q ∉ S) : X a q = 0 :=
    nativeRelativeHilbertCoefficient_zero_of_cutoff σ J i normalize D χ a q
      (image_eq_zero_of_notMem_tsupport hq)
  obtain ⟨r,hr,family,hH,hSmooth,hEq,hFrozen⟩ :=
    exists_nativeCayleyParameterFamily_of_compactSupport hσ hJ base C₀ X hC₀ hSmooth₀ hX
      (contMDiff_nativeRelativeHilbertCoefficient σ hσ J i normalize hU hi hN hdom hleft D χ hχ')
      hZero hS hOff hBase
  refine ⟨C₀,D,χ,S,r,family,hC₀,hBase,hχ',hχRange,hActive,hD,hS,hr,hH,hSmooth,hEq,?_⟩
  intro a q hq
  rcases hq with ha | hOff'
  · exact hFrozen a q (Or.inl ha)
  · have hχ0 : χ (q.1, i q.2) = 0 := by
      by_contra hne
      exact hOff' ((hActive q).1 hne)
    have hX0 := nativeRelativeHilbertCoefficient_zero_of_cutoff σ J i normalize D χ
      ((OpenPartialHomeomorph.univBall (0 : Λ) r) a) q hχ0
    change X ((OpenPartialHomeomorph.univBall (0 : Λ) r) a) q = 0 at hX0
    have hh := (hEq a q).2
    rw [hX0, add_zero] at hh
    exact hh.trans (hBase q).symm

end JainFirst.Native.Slice.Block.F3
