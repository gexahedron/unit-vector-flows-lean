module

public import JainFirst.Pairwise.HamiltonianImageStripData
public import JainFirst.Floer.V4.PairExistence.ChordEndRealization
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
public import JainFirst.Native.GluingConstantStrip
import JainFirst.GluingSpliceSpectral
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import all JainFirst.Pairwise.HamiltonianImageStripData
import all JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Ends
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.NativeInterface.V2.Sobolev
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all TauCeti.Geometry.Symplectic.Manifold.TwoForm
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Final-frame and zero-Hamiltonian end spectral realizations

Two general spectral-identification results used by blueprint action
`continuation-analysis--common-weight`:

1. **Exact final-time frame transfer** (`endSpectralRealization_chordFinalFrame`):
   for any compact symplectic manifold `(M, form)`, any `P : StripData form` and any chord `g`,
   `EndSpectralRealization P lower upper (chordFlow P 0) g gap` transfers with the **exact same
   positive gap** to `chordFinalFrameData P hω` on `(chordFinalLowerBrane P hω lower, upper)` at
   the constant chord `chordFinalFrameChord P hω g`. This identifies both `chordFinalFrameData
   (P.data s) hσ` (all ordinary stages `s`, including the base stage `s = ∅`) and
   `originalFinalData` without changing any gap or reselecting any datum.
2. **Noncompact zero-Hamiltonian end spectral realization**
   (`exists_endSpectralRealization_zeroHamiltonian`): for any symplectic manifold `(M, form)`
   (compact or noncompact, including `CobordismFixedBoundaryAmbient`), any zero-Hamiltonian datum
   `A` and transverse embedded Lagrangian branes `lower, upper`, every chord admits a literal
   `EndSpectralRealization` for the identity flow `fun _ x ↦ x`.
-/

@[expose] public noncomputable section

open Bundle Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationWeight

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

/-- Admissibility of a positive weight below a spectral gap is monotone downwards in `δ`. -/
theorem admissibleWeight_mono {δ' δ gap : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ δ)
    (h : AdmissibleWeight δ gap) : AdmissibleWeight δ' gap :=
  ⟨hδ', hle.trans_lt h.2⟩

section ZeroHamiltonian

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

private theorem tangentAt_iff_mem_tangent' (B : BraneData I M)
    (hB : Injective B.embedding) (b : B.carrier) {x : M} (hb : B.embedding b = x)
    (v : TangentSpace I x) :
    B.TangentAt x v ↔ (show E from v) ∈ (B.tangent b : Submodule ℝ E) := by
  constructor
  · rintro ⟨a, ha, hv⟩
    have he : a = b := hB (ha.trans hb.symm)
    subst a
    change v ∈ (B.tangent b : Submodule ℝ E).map (LinearMap.id : E →ₗ[ℝ] E) at hv
    simpa only [Submodule.map_id] using hv
  · intro hv
    refine ⟨b, hb, ?_⟩
    change v ∈ (B.tangent b : Submodule ℝ E).map (LinearMap.id : E →ₗ[ℝ] E)
    simpa only [Submodule.map_id] using hv

/-- The time-varying almost complex structure of a strip datum at a fixed point `x : M`, viewed
directly on the model space `E`. -/
def stripDataPointStructure (A : StripData form) (x : M) (t : ℝ) : AlmostComplexStructure E where
  toLinearMap := (A.complexStructure.tangentEndomorphism (t, x)).toLinearMap
  square_neg := by
    ext v
    exact ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply
      A.complexStructure (t, x) v

/-- The time-varying almost complex structure of a strip datum at a fixed point `x : M` is a
continuous path in `AlmostComplexStructure E`, with no compactness assumption on `M`. -/
theorem continuous_stripData_pointStructure (A : StripData form) (x : M) :
    Continuous (stripDataPointStructure A x) := by
  apply AlmostComplexStructure.continuous_iff.mpr
  apply continuous_clm_apply.mpr
  intro u
  have hm : ContMDiff 𝓘(ℝ) I.tangent ∞
      (fun t : ℝ ↦ (⟨x, A.complexStructure.tangentEndomorphism (t, x) u⟩ :
        TangentBundle I M)) :=
    (A.complexStructure.contMDiff_tangentEndomorphism.comp
      (contMDiff_id.prodMk contMDiff_const)).clm_bundle_apply
        (contMDiff_const (c := (⟨x, u⟩ : TangentBundle I M)))
  exact (FiberBundle.totalSpaceMk_isEmbedding E (TangentSpace I : M → Type) x
    ).isInducing.continuous_iff.mpr hm.continuous

/-- Every chord of a zero-Hamiltonian strip datum between transverse embedded Lagrangian branes
admits a literal `EndSpectralRealization` for the identity flow, without assuming `M` is compact. -/
theorem exists_endSpectralRealization_zeroHamiltonian
    (A : StripData form) (hform : form.IsNondegenerate)
    (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    (lower upper : BraneData I M) {L₀ L₁ : Set M}
    (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (hnd : NondegeneratePair (I₀ := lower.model) (I₁ := upper.model)
      A hform lower.embedding upper.embedding (fun _ x ↦ x))
    (g : HamiltonianChord A L₀ L₁) :
    ∃ gap, EndSpectralRealization A lower upper (fun _ x ↦ x) g gap := by
  have hconst (t : ℝ) : g.val (chordParameter t) = g.val chordStart :=
    JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian A hZero g (chordParameter t)
  have hlow : g.val chordStart ∈ lower.support := hL₀.symm ▸ g.property.1
  have hupp : g.val chordFinish ∈ upper.support := hL₁.symm ▸ g.property.2.1
  obtain ⟨a, ha⟩ := hlow
  obtain ⟨b, hb⟩ := hupp
  have hb0 : upper.embedding b = g.val chordStart :=
    hb.trans (JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian A hZero g chordFinish)
  let x := g.val chordStart
  let T₀ : Submodule ℝ E := lower.tangent a
  let T₁ : Submodule ℝ E := upper.tangent b
  have hmatch : (fun _ : ℝ ↦ fun y : M ↦ y) 1 (lower.embedding a) = upper.embedding b :=
    ha.trans hb0.symm
  have hcomp := hnd.2.2.2 a b hmatch
  change IsCompl (T₀.map (mfderiv I I id (lower.embedding a)).toLinearMap)
    (T₁.map LinearMap.id) at hcomp
  rw [mfderiv_id] at hcomp
  change IsCompl (T₀.map LinearMap.id) (T₁.map LinearMap.id) at hcomp
  rw [Submodule.map_id, Submodule.map_id] at hcomp
  have hplanes : StripGluing.TransverseChordPlanes (fun _ ↦ 0) T₀ T₁ := by
    apply (StripGluing.transverseChordPlanes_iff_disjoint_map continuous_const T₀ T₁).2
    simpa [show (1 : Module.End ℝ E) = LinearMap.id from rfl] using hcomp.disjoint
  let J : ℝ → AlmostComplexStructure E := stripDataPointStructure A x
  have hJ : Continuous J := continuous_stripData_pointStructure A x
  obtain ⟨gap, hgap, hbound⟩ := StripGluing.exists_chord_spectralGap continuous_const hJ hplanes
  let frame (t : ℝ) : TangentSpace I (g.val (chordParameter t)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.refl ℝ E
  refine ⟨gap, fun t _ ↦ hconst t, frame, J, T₀, T₁, ?_, ?_, ?_, ?_, ⟨hgap, hbound⟩⟩
  · intro t _ v
    change mfderiv I I id x v = v
    rw [mfderiv_id]
    rfl
  · intro t _ v
    change A.complexStructure.tangentEndomorphism (t, x) v =
      A.complexStructure.tangentEndomorphism (t, g.val (chordParameter t)) v
    rw [hconst t]
  · intro v
    have ha0 : lower.embedding a = g.val (chordParameter 0) := ha.trans (hconst 0).symm
    change v ∈ T₀ ↔ lower.TangentAt (g.val (chordParameter 0)) v
    exact (tangentAt_iff_mem_tangent' lower hnd.1.isEmbedding.injective a ha0 v).symm
  · intro v
    have hb1 : upper.embedding b = g.val (chordParameter 1) := hb0.trans (hconst 1).symm
    change v ∈ T₁ ↔ upper.TangentAt (g.val (chordParameter 1)) v
    exact (tangentAt_iff_mem_tangent' upper hnd.2.1.isEmbedding.injective b hb1 v).symm

/-- A finite chord carrier of a transverse zero-Hamiltonian pair admits a single positive cap
strictly below every chord's realized end spectral gap. -/
theorem exists_uniform_zeroH_endSpectralCap
    (A : StripData form) (hform : form.IsNondegenerate)
    (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    (lower upper : BraneData I M) {L₀ L₁ : Set M}
    (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (hnd : NondegeneratePair (I₀ := lower.model) (I₁ := upper.model)
      A hform lower.embedding upper.embedding (fun _ x ↦ x))
    (hFinite : Finite (HamiltonianChord A L₀ L₁)) :
    ∃ m > (0 : ℝ), ∃ gap : HamiltonianChord A L₀ L₁ → ℝ,
      ∀ g, m < gap g ∧ EndSpectralRealization A lower upper (fun _ x ↦ x) g (gap g) := by
  classical
  have hex (g : HamiltonianChord A L₀ L₁) :
      ∃ gap, EndSpectralRealization A lower upper (fun _ x ↦ x) g gap :=
    exists_endSpectralRealization_zeroHamiltonian A hform hZero lower upper hL₀ hL₁ hnd g
  choose gap hReal using hex
  have hPos (g : HamiltonianChord A L₀ L₁) : 0 < gap g := by
    obtain ⟨-, _, _, _, _, -, -, -, -, h⟩ := hReal g
    exact h.1
  let : Fintype (HamiltonianChord A L₀ L₁) := Fintype.ofFinite _
  by_cases h : (Finset.univ : Finset (HamiltonianChord A L₀ L₁)).Nonempty
  · let m := Finset.univ.inf' h gap
    have hm : 0 < m := (Finset.lt_inf'_iff h).2 fun q _ ↦ hPos q
    refine ⟨m / 2, half_pos hm, gap, fun g ↦ ⟨?_, hReal g⟩⟩
    exact (half_lt_self hm).trans_le (Finset.inf'_le gap (Finset.mem_univ g))
  · exact ⟨1, by norm_num, gap, fun g ↦ (h ⟨g, Finset.mem_univ g⟩).elim⟩

end ZeroHamiltonian

section FinalFrame

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} (P : StripData form) (hω : form.IsSymplectic)

/-- Forward time-one Hamiltonian flow carries any Lagrangian embedding to a Lagrangian embedding. -/
theorem chordFlowForward_lagrangianEmbedding {F₀ H₀ N₀ : Type}
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ F₀ H₀} [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
    {i₀ : N₀ → M} (h₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ i₀) :
    hω.isNondegenerate.IsLagrangianEmbedding I₀ (chordFlow P 0 1 ∘ i₀) := by
  let ψ : M ≃ₘ⟮I, I⟯ M := timeDependentFlowDiffeomorph
    (chordVectorField_complete P hω.isNondegenerate) (by simp)
    (chordVectorField_smooth P hω.isNondegenerate) 0 1
  have hψ : SmoothForm.mpullback ψ ψ.contMDiff form = form := by
    apply Subtype.ext
    rw [SmoothForm.coe_mpullback]
    exact chordFlow_mpullback P hω 0 1
  exact (ψ.isLagrangianEmbedding_diffeomorph_comp_iff (J := I₀) (f := i₀)
    (hσ := hω.isNondegenerate) (hσ₂ := hω.isNondegenerate) hψ).2 h₀

/-- The moved lower brane in the final-time frame (`chordFlow P 0 1 ∘ lower.embedding`). -/
def chordFinalLowerBrane (lower : BraneData I M) : BraneData I M :=
  { lower with embedding := chordFlow P 0 1 ∘ lower.embedding }

theorem chordFinalLowerBrane_support (lower : BraneData I M) :
    (chordFinalLowerBrane P lower).support = chordFinalLower P lower.support :=
  Set.range_comp (chordFlow P 0 1) lower.embedding

/-- Nondegeneracy of `(P, lower, upper)` transfers directly to `(chordFinalFrameData P hω,
chordFinalLowerBrane P lower, upper)` with the identity flow. -/
theorem nondegeneratePair_chordFinalFrame (lower upper : BraneData I M)
    (hnd : NondegeneratePair (I₀ := lower.model) (I₁ := upper.model)
      P hω.isNondegenerate lower.embedding upper.embedding (chordFlow P 0)) :
    NondegeneratePair (I₀ := (chordFinalLowerBrane P lower).model) (I₁ := upper.model)
      (chordFinalFrameData P hω) hω.isNondegenerate
      (chordFinalLowerBrane P lower).embedding upper.embedding (fun _ x ↦ x) := by
  dsimp only [chordFinalLowerBrane]
  refine nondegeneratePair_zero (chordFinalFrameData P hω) hω.isNondegenerate
    (chordFlow P 0 1 ∘ lower.embedding) upper.embedding
    (chordFlowForward_lagrangianEmbedding P hω hnd.1) hnd.2.1 (fun _ _ ↦ rfl) ?_
  intro a b hab
  have hflow_md : MDifferentiableAt I I (chordFlow P 0 1) (lower.embedding a) :=
    ((chordFlow_contMDiff P hω.isNondegenerate).comp
      ((contMDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contMDiff_id)).mdifferentiable
      (by simp) (lower.embedding a)
  have hlow_md : MDifferentiableAt lower.model I lower.embedding a :=
    hnd.1.isImmersion.contMDiff.mdifferentiable (by simp) a
  have hcomp_mf : mfderiv lower.model I (chordFlow P 0 1 ∘ lower.embedding) a =
      (mfderiv I I (chordFlow P 0 1) (lower.embedding a)).comp
        (mfderiv lower.model I lower.embedding a) :=
    mfderiv_comp a hflow_md hlow_md
  have hrange : (mfderiv lower.model I (chordFlow P 0 1 ∘ lower.embedding) a).range =
      (mfderiv lower.model I lower.embedding a).range.map
        (mfderiv I I (chordFlow P 0 1) (lower.embedding a)).toLinearMap := by
    rw [hcomp_mf]
    exact LinearMap.range_comp _ _
  change IsCompl (mfderiv lower.model I (chordFlow P 0 1 ∘ lower.embedding) a).range
    ((mfderiv upper.model I upper.embedding b).range.map
      (tangentSpaceCast I (upper.embedding b) (chordFlow P 0 1 (lower.embedding a))).toLinearMap)
  rw [hrange]
  exact hnd.2.2.2 a b hab

/-- Exact operator identification in the final-time frame: every realized spectral gap for a chord
`g` of `P` holds with the **exact same gap** for `chordFinalFrameChord P hω g` of
`chordFinalFrameData P hω`. -/
theorem endSpectralRealization_chordFinalFrame (lower upper : BraneData I M)
    {L₀ L₁ : Set M} (hL₀ : lower.support = L₀) (_hL₁ : upper.support = L₁)
    (hLowInj : Injective lower.embedding) (hLowMd : MDifferentiable lower.model I lower.embedding)
    (g : HamiltonianChord P L₀ L₁) {gap : ℝ}
    (h : EndSpectralRealization P lower upper (chordFlow P 0) g gap) :
    EndSpectralRealization (chordFinalFrameData P hω) (chordFinalLowerBrane P lower) upper
      (fun _ x ↦ x) (chordFinalFrameChord P hω g) gap := by
  let hnd := hω.isNondegenerate
  let g' := chordFinalFrameChord P hω g
  let x₀ := g.val chordStart
  let x₁ := g.val chordFinish
  obtain ⟨hchord, frame, J₀, F₀, F₁, hframe, hJ, hF₀, hF₁, hgap⟩ := h
  have h01 : chordFlow P 0 1 x₀ = x₁ := chord_eq_flow P hnd g chordFinish
  have h10 : chordFlow P 1 0 x₁ = x₀ := by
    rw [← h01, chordFlow_trans P hnd, chordFlow_self]
  have hg1 : g.val (chordParameter 1) = x₁ := by
    have : chordParameter 1 = chordFinish := by ext; simp [chordParameter, projIcc]
    rw [this]
  have hg0 : g.val (chordParameter 0) = x₀ := by
    have : chordParameter 0 = chordStart := by ext; simp [chordParameter, projIcc]
    rw [this]
  have hflow_md (s t : ℝ) (y : M) : MDifferentiableAt I I (chordFlow P s t) y :=
    ((chordFlow_contMDiff P hnd).comp
      ((contMDiff_const (c := (s, t))).prodMk contMDiff_id)).mdifferentiable (by simp) y
  have hframe_eq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (v : E) :
      frame t (chordFinalFrameTransport P hnd x₁ t v) = frame 1 v := by
    let w : E := mfderiv I I (chordFlow P 1 0) x₁ v
    have hcomp_t : chordFlow P 1 t = chordFlow P 0 t ∘ chordFlow P 1 0 := by
      funext y
      exact (chordFlow_trans P hnd 1 0 t y).symm
    have hcomp_1 : chordFlow P 0 1 ∘ chordFlow P 1 0 = id := by
      funext y
      exact (chordFlow_trans P hnd 1 0 1 y).trans (chordFlow_self P 1 y)
    have hdt : chordFinalFrameTransport P hnd x₁ t v = mfderiv I I (chordFlow P 0 t) x₀ w := by
      rw [chordFinalFrameTransport_apply, hcomp_t,
        mfderiv_comp x₁ (h10 ▸ hflow_md 0 t x₀) (hflow_md 1 0 x₁)]
      change mfderiv I I (chordFlow P 0 t) (chordFlow P 1 0 x₁)
          (mfderiv I I (chordFlow P 1 0) x₁ v) = _
      rw [h10]
      rfl
    have hd1 : v = mfderiv I I (chordFlow P 0 1) x₀ w := by
      have h1 := congrArg (fun f : M → M ↦ mfderiv I I f x₁ v) hcomp_1
      rw [mfderiv_id, mfderiv_comp x₁ (h10 ▸ hflow_md 0 1 x₀) (hflow_md 1 0 x₁)] at h1
      change mfderiv I I (chordFlow P 0 1) (chordFlow P 1 0 x₁)
          (mfderiv I I (chordFlow P 1 0) x₁ v) = v at h1
      rw [h10] at h1
      exact h1.symm
    have ht' := hframe t ht w
    have h1' := hframe 1 ⟨zero_le_one, le_rfl⟩ w
    change frame t (mfderiv I I (chordFlow P 0 t) x₀ w) = frame 0 w at ht'
    change frame 1 (mfderiv I I (chordFlow P 0 1) x₀ w) = frame 0 w at h1'
    rw [hdt, ht', ← h1', ← hd1]
  have hlow_mem : x₀ ∈ lower.support := hL₀.symm ▸ g.property.1
  obtain ⟨a, ha⟩ := hlow_mem
  let frame' (t : ℝ) : TangentSpace I (g'.val (chordParameter t)) ≃L[ℝ] E := frame 1
  refine ⟨fun t _ ↦ (chordFinalFrameChord_apply P hω g (chordParameter t)).trans
      (chordFinalFrameChord_apply P hω g chordStart).symm,
    frame', J₀, F₀, F₁, ?_, ?_, ?_, ?_, hgap⟩
  · intro t _ v
    change frame 1 (mfderiv I I id (g'.val chordStart) v) = frame 1 v
    rw [mfderiv_id]
    rfl
  · intro t ht v
    let e := chordFinalFrameTransport P hnd x₁ t
    have h1t : chordFlow P 1 t x₁ = g.val (chordParameter t) := by
      rw [← h01, chordFlow_trans P hnd, ← hchord t ht]
    change J₀ t (frame 1 v) =
      frame 1 ((chordFinalFrameData P hω).complexStructure.tangentEndomorphism
        (t, g'.val (chordParameter t)) v)
    rw [chordFinalFrameChord_apply]
    have hcff : (chordFinalFrameData P hω).complexStructure.tangentEndomorphism (t, x₁) v =
        e.symm (P.complexStructure.tangentEndomorphism (t, chordFlow P 1 t x₁) (e v)) := by
      change (chordFinalFrameFamily P hnd).tangentEndomorphism (t, x₁) v = _
      rw [chordFinalFrameFamily_apply]
      unfold chordFinalFrameStructure
      rfl
    rw [hcff, ← hframe_eq t ht (e.symm _), e.apply_symm_apply]
    have hJe : J₀ t (frame t (e v)) =
        frame t (P.complexStructure.tangentEndomorphism (t, g.val (chordParameter t)) (e v)) :=
      hJ t ht (e v)
    rw [← hframe_eq t ht v, hJe, h1t]
  · intro v
    have hv0 : frame 1 v = frame 0 (mfderiv I I (chordFlow P 1 0) x₁ v) := by
      have h0 := hframe_eq 0 ⟨le_rfl, zero_le_one⟩ v
      rw [chordFinalFrameTransport_apply] at h0
      exact h0.symm
    change frame 1 v ∈ F₀ ↔ (chordFinalLowerBrane P lower).TangentAt (g'.val (chordParameter 0)) v
    rw [hv0, hF₀, hg0, chordFinalFrameChord_apply]
    have hflow01_inj : Injective (chordFlow P 0 1) := fun y₁ y₂ hy ↦ by
      have h' := congrArg (chordFlow P 1 0) hy
      simpa only [chordFlow_trans P hnd, chordFlow_self] using h'
    have hLowerInj' : Injective (chordFinalLowerBrane P lower).embedding :=
      hflow01_inj.comp hLowInj
    have ha' : (chordFinalLowerBrane P lower).embedding a = x₁ := by
      change chordFlow P 0 1 (lower.embedding a) = x₁
      rw [ha, h01]
    rw [tangentAt_iff_mem_tangent' lower hLowInj a ha,
      tangentAt_iff_mem_tangent' (chordFinalLowerBrane P lower) hLowerInj' a ha']
    have hcomp_mf : mfderiv lower.model I (chordFlow P 0 1 ∘ lower.embedding) a =
        (mfderiv I I (chordFlow P 0 1) x₀).comp (mfderiv lower.model I lower.embedding a) := by
      rw [← ha]
      exact mfderiv_comp a (hflow_md 0 1 (lower.embedding a)) (hLowMd a)
    have hinv01 (w : E) : mfderiv I I (chordFlow P 1 0) x₁ (mfderiv I I (chordFlow P 0 1) x₀ w) = w := by
      have hc : chordFlow P 1 0 ∘ chordFlow P 0 1 = id := by
        funext y; exact (chordFlow_trans P hnd 0 1 0 y).trans (chordFlow_self P 0 y)
      have h' := congrArg (fun f : M → M ↦ mfderiv I I f x₀ w) hc
      rw [mfderiv_id, mfderiv_comp x₀ (h01 ▸ hflow_md 1 0 x₁) (hflow_md 0 1 x₀)] at h'
      change mfderiv I I (chordFlow P 1 0) (chordFlow P 0 1 x₀)
        (mfderiv I I (chordFlow P 0 1) x₀ w) = w at h'
      rwa [h01] at h'
    have hinv10 (w : E) : mfderiv I I (chordFlow P 0 1) x₀ (mfderiv I I (chordFlow P 1 0) x₁ w) = w := by
      have hc : chordFlow P 0 1 ∘ chordFlow P 1 0 = id := by
        funext y; exact (chordFlow_trans P hnd 1 0 1 y).trans (chordFlow_self P 1 y)
      have h' := congrArg (fun f : M → M ↦ mfderiv I I f x₁ w) hc
      rw [mfderiv_id, mfderiv_comp x₁ (h10 ▸ hflow_md 0 1 x₀) (hflow_md 1 0 x₁)] at h'
      change mfderiv I I (chordFlow P 0 1) (chordFlow P 1 0 x₁)
        (mfderiv I I (chordFlow P 1 0) x₁ w) = w at h'
      rwa [h10] at h'
    change mfderiv I I (chordFlow P 1 0) x₁ v ∈ (mfderiv lower.model I lower.embedding a).range ↔
      v ∈ (mfderiv lower.model I (chordFlow P 0 1 ∘ lower.embedding) a).range
    rw [hcomp_mf]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_⟩
      have hw' : (mfderiv lower.model I lower.embedding a w : E) = mfderiv I I (chordFlow P 1 0) x₁ v := hw
      change mfderiv I I (chordFlow P 0 1) x₀ (mfderiv lower.model I lower.embedding a w : E) = v
      rw [hw', hinv10]
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_⟩
      have hw' : mfderiv I I (chordFlow P 0 1) x₀ (mfderiv lower.model I lower.embedding a w : E) = v := hw
      change (mfderiv lower.model I lower.embedding a w : E) = mfderiv I I (chordFlow P 1 0) x₁ v
      rw [← hw']
      exact (hinv01 _).symm
  · intro v
    change frame 1 v ∈ F₁ ↔ upper.TangentAt (g'.val (chordParameter 1)) v
    rw [chordFinalFrameChord_apply]
    have h1 : g.val chordFinish = g.val (chordParameter 1) := hg1.symm
    change frame 1 v ∈ F₁ ↔ upper.TangentAt (g.val chordFinish) v
    rw [h1]
    exact hF₁ v

/-- Final-frame spectral realization for an arbitrary chord `g'` of `chordFinalFrameData P hω`,
obtained via `chordFinalFrameChordEquiv`. -/
theorem endSpectralRealization_chordFinalFrame_of_chord (lower upper : BraneData I M)
    {L₀ L₁ : Set M} (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (hLowInj : Injective lower.embedding) (hLowMd : MDifferentiable lower.model I lower.embedding)
    (hGaps : ∀ g : HamiltonianChord P L₀ L₁,
      ∃ gap, EndSpectralRealization P lower upper (chordFlow P 0) g gap)
    (g' : HamiltonianChord (chordFinalFrameData P hω) (chordFinalLower P L₀) L₁) :
    let g := (chordFinalFrameChordEquiv P hω).symm g'
    ∃ gap, EndSpectralRealization P lower upper (chordFlow P 0) g gap ∧
      EndSpectralRealization (chordFinalFrameData P hω) (chordFinalLowerBrane P lower) upper
        (fun _ x ↦ x) g' gap := by
  intro g
  obtain ⟨gap, hgap⟩ := hGaps g
  have hEq : chordFinalFrameChord P hω g = g' := by
    rw [← chordFinalFrameChordEquiv_apply P hω g]
    exact (chordFinalFrameChordEquiv P hω).apply_symm_apply g'
  refine ⟨gap, hgap, ?_⟩
  rw [← hEq]
  exact endSpectralRealization_chordFinalFrame P hω lower upper hL₀ hL₁ hLowInj hLowMd g hgap

end FinalFrame

end JainFirst.Unconditional.ContinuationWeight
