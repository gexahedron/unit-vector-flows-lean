module

public import JainFirst.Pairwise.CobordismFixedBoundaryCompactCayleyFamily
public import JainFirst.Native.NativeRelativeHilbertFamily
import all JainFirst.Native.NativeRelativeHilbertFamily
public import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import all JainFirst.Native.NativeCompatibleDirections

/-! A compact free core in a noncompact native target supports one
actual Hilbert-parameter family. The ambient cutoff is one near the
core; its whole closed support stays inside the admissible region. -/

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
  (J : SmoothAlmostComplexStructure I M)
  (i : M → A) (normalize : A → M)

local notation "Λ" => HilbertParameters
local notation "Time" => ℝ × M
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I
local notation "End" => E →L[ℝ] E
local notation "EndAt" x:max => TangentSpace I x →L[ℝ] TangentSpace I x

/-- Construct the actual compatible family on a noncompact target from
the Hilbert dictionary, a compact free core and a supplied valid native
Cayley base. The same compact support works for all parameter values. -/
theorem exists_nativeRelativeHilbertFamily_of_compactCore
    {U : Set A} (hU : IsOpen U) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (hiClosed : IsClosedEmbedding i)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (hJ : ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x))
    (base : StripData (I := I) (M := M) σ)
    (C₀ : ∀ q : Time, EndAt q.2)
    (hC₀ : ∀ q, (C₀ q).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2))
    (hSmooth₀ : ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.2 (C₀ q)))
    (hBase : ∀ q : Time, base.complexStructure.tangentEndomorphism q =
      compatibleCayleyFormula (show End from J.toEndomorphism q.2) (C₀ q))
    {K O : Set Time} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (D : Compacts (ℝ × A)) (χ : ℝ × A → ℝ) (S : Set Time) (r : ℝ)
      (family : Λ → StripData σ),
      ContDiff ℝ ∞ χ ∧ (∀ q ∈ K, χ (q.1, i q.2) = 1) ∧
      tsupport χ ⊆ interior (D : Set (ℝ × A)) ∧ IsCompact S ∧ S ⊆ O ∧
      0 < r ∧ (∀ a, (family a).hamiltonian = base.hamiltonian) ∧
      JointStripComplexSmooth (fun a ↦ (family a).complexStructure) ∧
      (∀ a (q : Time),
        (fun C : EndAt q.2 ↦
          C.toLinearMap ∈ (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2) ∧
          (family a).complexStructure.tangentEndomorphism q =
            compatibleCayleyFormula (show End from J.toEndomorphism q.2) C)
          (C₀ q + nativeRelativeHilbertCoefficient σ J i normalize D χ
            ((OpenPartialHomeomorph.univBall (0 : Λ) r) a) q)) ∧
      ∀ a q, (a = 0 ∨ q ∉ S) →
        (family a).complexStructure.tangentEndomorphism q = base.complexStructure.tangentEndomorphism q := by
  let e (q : Time) : ℝ × A := (q.1, i q.2)
  have he : IsClosedEmbedding e := IsClosedEmbedding.id.prodMap hiClosed
  let read (p : ℝ × A) : Time := (p.1, normalize p.2)
  let V := (univ : Set ℝ) ×ˢ U ∩ read ⁻¹' O
  have hRead : ContinuousOn read (univ ×ˢ U) :=
    continuous_fst.continuousOn.prodMk
      (hN.continuousOn.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2))
  have hV : IsOpen V := hRead.isOpen_inter_preimage (isOpen_univ.prod hU) hO
  have heK : e '' K ⊆ V := by
    rintro p ⟨q,hq,rfl⟩
    exact ⟨⟨mem_univ _,hdom (mem_univ _)⟩, by change (q.1, normalize (i q.2)) ∈ O
                                              rw [hleft]
                                              exact hKO hq⟩
  obtain ⟨χ,hχ,hχOne,hχC,hχV,_⟩ := (hK.image he.continuous).exists_contMDiff_one_nhds_tsupport_subset
    𝓘(ℝ, ℝ × A) hV heK
  obtain ⟨D₀,hD₀,hD⟩ := exists_compact_superset (show IsCompact (tsupport χ) from hχC)
  let D : Compacts (ℝ × A) := ⟨D₀,hD₀⟩
  let S : Set Time := e ⁻¹' tsupport χ
  have hS : IsCompact S := he.isCompact_preimage hχC
  have hSO : S ⊆ O := by
    intro q hq
    have hh := (hχV hq).2
    change (q.1, normalize (i q.2)) ∈ O at hh
    rwa [hleft] at hh
  have hOne (q : Time) (hq : q ∈ K) : χ (q.1, i q.2) = 1 := by
    have h := mem_of_mem_nhds ((nhds_le_nhdsSet (show e q ∈ e '' K from ⟨q,hq,rfl⟩)) hχOne)
    exact h
  have hχ' : ContDiff ℝ ∞ χ := hχ.contDiff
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
  exact ⟨D,χ,S,r,family,hχ',hOne,hD,hS,hSO,hr,hH,hSmooth,hEq,hFrozen⟩

end JainFirst.Native.Slice.Block.F3
