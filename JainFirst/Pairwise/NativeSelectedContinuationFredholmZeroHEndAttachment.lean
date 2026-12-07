module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmZeroHFrozenPrincipal
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmZeroHFrozenGauge
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmNormalizedEndAttachment

/-! Lift the actual identity-flow spectral certificate through the
original frozen physical tube. The two constant normalized chord
planes are obtained from the literal weighted chart's endpoint frames. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E H M A X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}

local notation "Width" => Icc (0 : ℝ) 1
local notation "Point" => ℝ × ℝ

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] in
/-- The selected fixed tangent coordinates identify the exact pulled
back end plane with the tangent of the original physical brane. -/
theorem zeroHNormalizedPlane_of_actualTrace
    (hω : form.IsNondegenerate) (x₀ : M) (b : BraneData I M)
    (hLag : hω.IsLagrangianEmbedding b.model b.embedding) (hAt : x₀ ∈ b.support)
    (e F : E ≃L[ℝ] TangentSpace I x₀) (G : E ≃L[ℝ] E) (P : Submodule ℝ E)
    (hTrace : ∀ v, v ∈ P ↔ b.TangentAt x₀ (F v)) (hGauge : ∀ v, F (G v) = e v) :
    let σ := (hω.symplecticFormAt x₀).transport e.symm.toLinearEquiv
    let Q := P.comap G.toContinuousLinearMap.toLinearMap
    σ.IsLagrangian Q ∧ MapsTo G Q P ∧ MapsTo G.symm P Q ∧ ∀ v ∈ Q, b.TangentAt x₀ (e v) := by
  let Q := P.comap G.toContinuousLinearMap.toLinearMap
  have hB (v : E) : v ∈ Q ↔ b.TangentAt x₀ (e v) := by
    change G v ∈ P ↔ b.TangentAt x₀ (e v)
    rw [hTrace, hGauge]
  obtain ⟨p,hp⟩ := hAt
  let d (x : M) : TangentSpace I x ≃L[ℝ] E := e.symm
  have hB' (v : E) : d (b.embedding p) v ∈ Q ↔ b.TangentAt (b.embedding p) v := by
    refine (hB (e.symm v)).trans ?_
    rw [e.apply_symm_apply]
    exact (congrArg (fun x : M ↦ b.TangentAt x (show E from v)) hp.symm).to_iff
  have H := isLagrangian_of_retainedBraneTrace hω b p hLag (d (b.embedding p)) Q hB'
  have he := congrArg (fun x : M ↦ ((hω.symplecticFormAt x).transport (d x).toLinearEquiv).IsLagrangian Q) hp
  refine ⟨he.mp H, fun _ hv ↦ hv, ?_, fun v hv ↦ (hB v).1 hv⟩
  intro v hv
  change G (G.symm v) ∈ P
  rwa [G.apply_symm_apply]

/-- The literal original physical zero-Hamiltonian end (including its
nonzero coordinate potential from the time-varying chart) is normalized
using the existing retained spectral certificate, at its own gap. -/
theorem exists_zeroHEndAttachment_of_actualFrozenReadout
    (P : StripData form) (hω : form.IsSymplectic) {L₀ L₁ : Set M}
    (g : HamiltonianChord P L₀ L₁) (lower upper : BraneData I M)
    (hLag₀ : hω.isNondegenerate.IsLagrangianEmbedding lower.model lower.embedding)
    (hLag₁ : hω.isNondegenerate.IsLagrangianEmbedding upper.model upper.embedding)
    (hg₀ : g.val chordStart ∈ lower.support) (hg₁ : g.val chordStart ∈ upper.support)
    {δ gap : ℝ} (hGap : δ < gap)
    (hSpec : EndSpectralRealization P lower upper (fun _ x ↦ x) g gap)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (a₀ : HilbertParameters)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (q : X × E → A) (hq : ContDiff ℝ ∞ q) (clock : X → Point)
    (χ : ℝ → X) (hχ : ContDiffOn ℝ ∞ χ Width) (s₀ : ℝ)
    (hClock : ∀ t ∈ Width, clock (χ t) = (s₀,t))
    (hAt : ∀ t ∈ Width, q (χ t,(0 : E)) = i (g.val chordStart))
    (F : ℝ → E ≃L[ℝ] TangentSpace I (g.val chordStart))
    (hF : ∀ t ∈ Width, ∀ v, vertical q (χ t,(0 : E)) v = mfderiv I 𝓘(ℝ,A) i (g.val chordStart) (F t v))
    (hZero : ∀ t y, (family.data a₀).hamiltonian ((s₀,t),y) = 0)
    (hEndJ : ∀ t y, D₀.complexStructure.tangentEndomorphism ((s₀,t),y) =
      P.complexStructure.tangentEndomorphism (t,y))
    (normalize : A → M) {U : Set A} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U) (hiU : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (hx : g.val chordStart ∈ ψ.source)
    (P₀ P₁ : Submodule ℝ E)
    (hP₀ : ∀ v, v ∈ P₀ ↔ lower.TangentAt (g.val chordStart) (F 0 v))
    (hP₁ : ∀ v, v ∈ P₁ ↔ upper.TangentAt (g.val chordStart) (F 1 v)) :
    let J := continuationSpatialAmbientStructure i normalize D₀.complexStructure
    let H := selectedContinuationAmbientHamiltonian i normalize family
    let Jp (t : ℝ) := principal q clock J (a₀, frozenFeatureJet χ t,(0 : E))
    let Zp (t : ℝ) := fderiv ℝ (fun x : E ↦ zeroth q clock J H (a₀, frozenFeatureJet χ t,x)) 0
    Nonempty (NormalizedEndAttachment δ P₀ P₁ Jp Zp) := by
  let x := g.val chordStart
  let e := (partialChartFrame ψ x hx).symm
  let N := zeroHEndNormalizedACS P x e
  let Dᵢ := mfderiv I 𝓘(ℝ,A) i x
  have hDᵢ : Injective Dᵢ := i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x
  have hVert (t : ℝ) (ht : t ∈ Width) : Injective (vertical q (χ t,(0 : E))) ∧
      (vertical q (χ t,(0 : E))).range = Dᵢ.range := by
    constructor
    · intro v w h
      exact (F t).injective (hDᵢ ((hF t ht v).symm.trans (h.trans (hF t ht w))))
    · apply le_antisymm
      · rintro w ⟨v,rfl⟩
        exact ⟨F t v,(hF t ht v).symm⟩
      · rintro w ⟨v,rfl⟩
        exact ⟨(F t).symm v,(hF t ht _).trans (congrArg Dᵢ ((F t).apply_symm_apply v))⟩
  obtain ⟨G,hG,hG',hVertG,hCancel⟩ := exists_actualZeroHFrozenGauge_cancellation family a₀ hω.isNondegenerate
    i q hq clock χ hχ x hAt hVert (fun t ht y ↦ by rw [hClock t ht]; exact hZero t y)
    normalize hU hN hiU hleft ψ hx
  have hVertG' (t : ℝ) (ht : t ∈ Width) (v : E) :
      vertical q (χ t,(0 : E)) (G t v) = Dᵢ (e v) := hVertG t ht v
  have hGTrue (t : ℝ) (ht : t ∈ Width) (v : E) : F t (G t v) = e v :=
    hDᵢ ((hF t ht (G t v)).symm.trans (hVertG' t ht v))
  have hJp := zeroHFrozenReadout_principal_intertwine P D₀ x s₀ a₀ i normalize hU hN hiU hleft e q clock χ G
    hAt hClock (fun t ht ↦ (hVert t ht).1) hVertG' hEndJ
  let Q₀ := P₀.comap (G 0).toContinuousLinearMap.toLinearMap
  let Q₁ := P₁.comap (G 1).toContinuousLinearMap.toLinearMap
  obtain ⟨hQ₀,hG₀,hI₀,hTrace₀⟩ := zeroHNormalizedPlane_of_actualTrace hω.isNondegenerate x lower hLag₀ hg₀
    e (F 0) (G 0) P₀ hP₀ (hGTrue 0 ⟨le_rfl,zero_le_one⟩)
  obtain ⟨hQ₁,hG₁,hI₁,hTrace₁⟩ := zeroHNormalizedPlane_of_actualTrace hω.isNondegenerate x upper hLag₁ hg₁
    e (F 1) (G 1) P₁ hP₁ (hGTrue 1 ⟨zero_le_one,le_rfl⟩)
  exact ⟨{
    form := (hω.isNondegenerate.symplecticFormAt x).transport e.symm.toLinearEquiv
    J := N, Q₀ := Q₀, Q₁ := Q₁, Q₀_lag := hQ₀, Q₁_lag := hQ₁
    J_compatible := fun t _ ↦ zeroHEndNormalizedACS_compatible P hω x e t
    J_continuous := zeroHEndNormalizedACS_continuous P x e
    gap := gap, retained_lt_gap := hGap
    transverse := fun _ h ↦ zeroHEndNormalizedACS_shiftTransverse P lower upper g hSpec e Q₀ Q₁ hTrace₀ hTrace₁ h
    gauge := G, gauge_smooth := hG, inverse_smooth := hG'
    gauge_lower := hG₀, gauge_upper := hG₁, inverse_lower := hI₀, inverse_upper := hI₁
    principal_intertwines := fun t ht v ↦ (hJp t ht v).symm
    potential_cancels := hCancel }⟩

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
