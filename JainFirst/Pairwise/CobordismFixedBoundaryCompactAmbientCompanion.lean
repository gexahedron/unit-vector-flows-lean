module

public import JainFirst.Pairwise.CobordismFixedBoundaryCompactCayleyFamily
public import JainFirst.Native.NativeAmbientCompanionDerivative
public import JainFirst.Analysis.SmoothHilbertParameterBall
import all JainFirst.Native.NativeAmbientCompanionFamily
import all JainFirst.Native.NativeCompatibleDirections

/-! A scalar companion for an actual ambient direction on the same
noncompact target. This permits smoothness of framed ambient derivatives
to be checked by differentiating a true joint residual. -/

public noncomputable section

open Bundle Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  (σ : SmoothTwoForm I M) (hσ : σ.IsNondegenerate) (J : SmoothAlmostComplexStructure I M)
  (i : M → A) (normalize : A → M)

local notation "Time" => ℝ × M
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I
local notation "End" => E →L[ℝ] E
local notation "EndAt" x:max => TangentSpace I x →L[ℝ] TangentSpace I x

/-- A fixed constant ambient direction has an actual smooth companion
through the given current datum. Its scalar velocity can be normalized
so that the exact original inverse-Cayley derivative is read everywhere. -/
theorem exists_nativeAmbientCompanion_of_compactSupport
    {U : Set A} (hU : IsOpen U) (hi : ContMDiff I 𝓘(ℝ,A) ∞ i)
    (hN : ContMDiffOn 𝓘(ℝ,A) I ∞ normalize U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (hJ : ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x))
    (base : StripData σ) (C₀ : ∀ q : Time, EndAt q.2)
    (hC₀ : ∀ q, (C₀ q).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2))
    (hSmooth₀ : ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.2 (C₀ q)))
    (hBase : ∀ q : Time, base.complexStructure.tangentEndomorphism q =
      compatibleCayleyFormula (show End from J.toEndomorphism q.2) (C₀ q))
    (χ : ℝ × A → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {K : Set Time} (hK : IsCompact K)
    (hOff : ∀ q ∉ K, χ (q.1,i q.2) = 0)
    (Q : A →L[ℝ] A) :
    ∃ (family : ℝ → StripData σ) (d : ℝ),
      (∀ a, (family a).hamiltonian = base.hamiltonian) ∧
      JointStripComplexSmooth (fun a ↦ (family a).complexStructure) ∧
      (∀ a q, (a = 0 ∨ q ∉ K) →
        (family a).complexStructure.tangentEndomorphism q = base.complexStructure.tangentEndomorphism q) ∧
      ∀ q : Time,
        let read (a : ℝ) : End := (family a).complexStructure.tangentEndomorphism q
        DifferentiableAt ℝ read 0 ∧ fderiv ℝ read 0 d =
          χ (q.1, i q.2) •
            fderiv ℝ (compatibleCayleyFormula (show End from J.toEndomorphism q.2)) (C₀ q)
              (nativeCompatibleDirectionCLM σ J q.2
                (spatialRestrictEndomorphismCLM (I := I) i normalize q.2 Q)) := by
  let X (b : ℝ) (q : Time) := constantAmbientCayleyShift σ J i normalize χ Q b q
  have hInv : σ.Invariant J := σ.invariant_iff.2 (fun x v w ↦ by
    simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      ContinuousLinearMap.coe_coe] using (hJ x).invariant_apply v w)
  have hX (b : ℝ) (q : Time) : (X b q).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleTangentSpace (J.almostComplexStructureAt q.2) :=
    nativeCompatibleDirection_mem σ J hσ hInv _ _
  have hxSmooth := (contMDiff_constantAmbientCayleyShift σ hσ J i normalize hU hi hN hdom hleft
    χ hχ Q).comp
      (contMDiff_snd.prodMk contMDiff_fst : ContMDiff (ModelWithCorners.prod (𝓘(ℝ)) Iₜ) (ModelWithCorners.prod Iₜ (𝓘(ℝ))) ∞ Prod.swap)
  have hZero (q : Time) : X 0 q = 0 :=
    constantAmbientCayleyShift_eq_zero σ J i normalize χ Q 0 q (zero_mul _)
  have hOff' (b : ℝ) (q : Time) (hq : q ∉ K) : X b q = 0 :=
    constantAmbientCayleyShift_eq_zero σ J i normalize χ Q b q (by rw [hOff q hq,mul_zero])
  obtain ⟨r,hr,family,hH,hSmooth,hEq,hFrozen⟩ :=
    exists_nativeCayleyParameterFamily_of_compactSupport hσ hJ base C₀ X hC₀ hSmooth₀
      hX hxSmooth hZero hK hOff' hBase
  obtain ⟨d,hd⟩ := surjective_fderiv_univBall (P := ℝ) hr (0 : ℝ) 1
  refine ⟨family,d,hH,hSmooth,hFrozen,fun q ↦ ?_⟩
  exact fderiv_nativeAmbientCompanion_family σ J i normalize hσ q (C₀ q) (hC₀ q)
    χ Q d hd family (fun b ↦ (hEq b q).2)

end JainFirst.Native.Slice.Block.F3
