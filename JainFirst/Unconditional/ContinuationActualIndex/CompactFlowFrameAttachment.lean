module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmNormalizedEndAttachment
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactFrozenCancellation
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFrozenPrincipalGauge

/-! Retain the actual full-chord frame in the frozen attachment. This strengthens
the Fredholm supplier in NativeSelectedContinuationFredholmCompactEndAttachment. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8200000

variable {E H M A B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures E A
local notation "side" out => ite (out = true) chordStart chordFinish
local notation "sclock" out => ite (out = true) (-2 : ℝ) 2

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁] [I₀.Boundaryless] [I₁.Boundaryless]
  [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The projections must be the actual trace projections of this compact
frame, and the spectral gap must be the retained gap of this actual
full chord. No analytically regular end operator is an input. -/
theorem exists_compactEndAttachment_withFlowFrame
    (P : StripData form) (hω : form.IsSymplectic) {L₀ L₁ : Set M}
    (g : HamiltonianChord P L₀ L₁) (lower upper : BraneData I M)
    (hLag₀ : hω.isNondegenerate.IsLagrangianEmbedding lower.model lower.embedding)
    (hLag₁ : hω.isNondegenerate.IsLagrangianEmbedding upper.model upper.embedding)
    (hg₀ : g.val (chordParameter 0) ∈ lower.support)
    (hg₁ : g.val (chordParameter 1) ∈ upper.support)
    {δ gap : ℝ} (hGap : δ < gap)
    (hSpec : EndSpectralRealization P lower upper (chordFlow P 0) g gap)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (a₀ : HilbertParameters)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (u : C(Square, M)) (F : CobordismFixedBoundaryAmbientFrame i u)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix) (out : Bool)
    (hFace : ∀ τ : ChordInterval, u (side out, τ) = g.val τ)
    (hχ : ContDiffOn ℝ ∞ (compactContinuationFrozenFeature i u F.matrix out) Width)
    (hF : ContDiffOn ℝ ∞ (fun t ↦ F.matrix (side out,chordParameter t)) Width)
    (hEndH : ∀ t y, (family.data a₀).hamiltonian ((sclock out,t),y) = P.hamiltonian (t,y))
    (hEndJ : ∀ t y, D₀.complexStructure.tangentEndomorphism ((sclock out,t),y) =
      P.complexStructure.tangentEndomorphism (t,y))
    (normalize : A → M) {U : Set A} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U) (hiU : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (hx : g.val chordStart ∈ ψ.source)
    (P₀ P₁ : Submodule ℝ E)
    (hP₀ : ∀ v, v ∈ P₀ ↔ lower.TangentAt (g.val (chordParameter 0))
      (F.frame (side out,chordParameter 0) v))
    (hP₁ : ∀ v, v ∈ P₁ ↔ upper.TangentAt (g.val (chordParameter 1))
      (F.frame (side out,chordParameter 1) v)) :
    let q (p : Feature × E) := T.smoothReadout (p.1.2,p.2)
    let clock (p : Feature) := (p.1,p.2.1)
    let χ := compactContinuationFrozenFeature i u F.matrix out
    let J := continuationSpatialAmbientStructure i normalize D₀.complexStructure
    let H := selectedContinuationAmbientHamiltonian i normalize family
    let Jp (t : ℝ) := principal q clock J (a₀, frozenFeatureJet χ t, (0 : E))
    let Zp (t : ℝ) := fderiv ℝ (fun x : E ↦ zeroth q clock J H (a₀, frozenFeatureJet χ t,x)) 0
    ∃ B : NormalizedEndAttachment δ P₀ P₁ Jp Zp,
      ∀ t ∈ Width, ∀ v : E,
        (F.frame (side out,chordParameter t) (B.gauge t v) : E) =
          chordFlowTangentTransport P hω.isNondegenerate (g.val chordStart) t
            ((partialChartFrame ψ (g.val chordStart) hx).symm v) := by
  let e := (partialChartFrame ψ (g.val chordStart) hx).symm
  let q (p : Feature × E) := T.smoothReadout (p.1.2,p.2)
  let clock (p : Feature) := (p.1,p.2.1)
  let χ := compactContinuationFrozenFeature i u F.matrix out
  let J := continuationSpatialAmbientStructure i normalize D₀.complexStructure
  let H := selectedContinuationAmbientHamiltonian i normalize family
  let Jp (t : ℝ) := principal q clock J (a₀, frozenFeatureJet χ t,(0 : E))
  let Zp (t : ℝ) := fderiv ℝ (fun x : E ↦ zeroth q clock J H (a₀, frozenFeatureJet χ t,x)) 0
  let N := compactEndNormalizedACS P hω.isNondegenerate (g.val chordStart) e
  let Y := compactHamiltonianChordDisplacement P i (compactChordDisplacementInitial ψ (g.val chordStart))
  obtain ⟨G,hG,hG',hVert,hCancel⟩ := exists_actualCompactFrozenGauge_cancellation P hω.isNondegenerate g
    family a₀ i j₀ j₁ u F T out hFace hχ hF hEndH normalize hU hN hiU hleft ψ hx
  have hC := (compactFrozenReadoutGeometry i j₀ j₁ u F T out).2
  have hY := (compactHamiltonianChordDisplacement_actualChord P hω.isNondegenerate g i i.contMDiff ψ hx).2
  have hC' (t : ℝ) (_ : t ∈ Width) : q (χ t,(0 : E)) = i (g.val (chordParameter t)) :=
    (hC t).1.trans (congrArg i (hFace (chordParameter t)))
  have hClock (t : ℝ) (ht : t ∈ Width) : clock (χ t) = (sclock out,t) := by
    change (sclock out,(chordParameter t : ℝ)) = _
    rw [congrArg Subtype.val (projIcc_of_mem zero_le_one ht)]
  have hJp := compactFrozenReadout_principal_intertwine P hω.isNondegenerate g a₀ i ψ hx normalize
    hU hN hiU hleft D₀ (sclock out) hEndJ q clock χ G hC' hClock (fun t _ ↦ (hC t).2.2) hVert
  have hTrue (t : ℝ) (ht : t ∈ Width) (v : E) :
      (F.frame (side out,chordParameter t) (G t v) : E) =
        chordFlowTangentTransport P hω.isNondegenerate (g.val chordStart) t (e v) := by
    let y := g.val (chordParameter t)
    let Dᵢ := mfderiv I 𝓘(ℝ, A) i y
    apply i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) y
    change Dᵢ (F.frame (side out,chordParameter t) (G t v)) =
      Dᵢ (chordFlowTangentTransport P hω.isNondegenerate (g.val chordStart) t (e v))
    have he := F.matrix_eq (side out,chordParameter t) (G t v)
    have hf := congrArg (fun x : M ↦ mfderiv I 𝓘(ℝ,A) i x
      (show E from F.frame (side out,chordParameter t) (G t v))) (hFace (chordParameter t))
    exact (he.trans hf).symm.trans
      ((congrArg (fun D : E →L[ℝ] A ↦ D (G t v)) (hC t).2.1).symm.trans
        ((hVert t ht v).trans ((hY t ht).1 v)))
  let Q₀ := P₀.comap (G 0).toContinuousLinearMap.toLinearMap
  let Q₁ := P₁.comap (G 1).toContinuousLinearMap.toLinearMap
  obtain ⟨hQ₀,hG₀,hI₀,hTrace₀⟩ := compactNormalizedPlane_of_actualTrace P hω g 0 ⟨le_rfl,zero_le_one⟩ e
    lower hLag₀ hg₀ (F.frame (side out,chordParameter 0)) (G 0) P₀ hP₀ (hTrue 0 ⟨le_rfl,zero_le_one⟩)
  obtain ⟨hQ₁,hG₁,hI₁,hTrace₁⟩ := compactNormalizedPlane_of_actualTrace P hω g 1 ⟨zero_le_one,le_rfl⟩ e
    upper hLag₁ hg₁ (F.frame (side out,chordParameter 1)) (G 1) P₁ hP₁ (hTrue 1 ⟨zero_le_one,le_rfl⟩)
  exact ⟨{
    form := (hω.isNondegenerate.symplecticFormAt (g.val chordStart)).transport e.symm.toLinearEquiv
    J := N, Q₀ := Q₀, Q₁ := Q₁, Q₀_lag := hQ₀, Q₁_lag := hQ₁
    J_compatible := fun t _ ↦ compactEndNormalizedACS_compatible P hω (g.val chordStart) e t
    J_continuous := compactEndNormalizedACS_continuous P hω.isNondegenerate (g.val chordStart) e
    gap := gap, retained_lt_gap := hGap
    transverse := fun _ h ↦ compactEndNormalizedACS_shiftTransverse P hω g lower upper hSpec e Q₀ Q₁ hTrace₀ hTrace₁ h
    gauge := G, gauge_smooth := hG, inverse_smooth := hG'
    gauge_lower := hG₀, gauge_upper := hG₁, inverse_lower := hI₀, inverse_upper := hI₁
    principal_intertwines := fun t ht v ↦ (hJp t ht v).symm
    potential_cancels := hCancel },hTrue⟩

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
