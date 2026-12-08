module

public import JainFirst.Unconditional.ContinuationChordEnds.FinalFrame
public import JainFirst.NativeInterface.V2.Data
public import JainFirst.Floer.ContinuationEnergy
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.Floer.ContinuationEnergy

/-!
# Complete finite-energy limit levels at their chord ends

Blueprint action `continuation-maps--central-level-chord-ends` ("Complete finite-energy limit levels at
their chord ends"):

"Every smooth finite-energy solution with compact image closure of a retained limit equation which
agrees exactly, together with its boundary slices, with the retained autonomous endpoint problems
outside a finite source interval converges at both ends to complete chords of those identical endpoint
problems and determines a native ContinuationStrip with those chords."

`exists_continuationStrip_of_limitLevel` is the generic theorem. The limit equation is an arbitrary
`ContinuationData K` with arbitrary boundary slice families `lower`, `upper`; it agrees exactly with
the autonomous strip data `ANeg` on `(-∞, -R]` and `APos` on `[R, ∞)` (`ContinuationData.ExactOnStripData`),
and its slices are the supports of the fixed branes there and at the two compactified ends. The
solution `v` is given in the form delivered by the central equation passage (intrinsic equation of `K`,
labels `lower (stripParameter s)`, `upper (stripParameter s)`), on the whole closed strip, with compact
image closure and integrable intrinsic density. Each endpoint datum is in one of the two retained
regimes (`EndpointRegime`): zero Hamiltonian on a possibly noncompact target, or arbitrary Hamiltonian
on a compact target; in both, the hypothesis is the retained nondegeneracy of the endpoint operators
(`NativeInterface.V2.NondegeneratePair` with the identity, resp. the actual, flow).

The conclusion establishes the two complete chords and the uniform convergence of `v` to them first,
from the half-strip analysis of ZeroHEnd.lean and FinalFrame.lean; no end chord, end convergence, tail
estimate or end jet is assumed. It then builds the native `ContinuationStrip K lower upper xPos xNeg` whose
strip map is `v`, with the same density and energy. All constants depend on the one map `v`.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationChordEnds

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)

/-- **The two retained endpoint regimes.** Either the endpoint datum has zero Hamiltonian (the target
may be noncompact) and its asymptotic operators are nondegenerate for the identity flow, or the target
is compact and the operators are nondegenerate for the actual Hamiltonian flow `chordFlow A 0`. -/
def EndpointRegime (hω : form.IsSymplectic) (A : StripData form) (L₀ L₁ : BraneData I M) : Prop :=
  ((∀ t x, A.hamiltonian (t, x) = 0) ∧
      NondegeneratePair (I₀ := L₀.model) (I₁ := L₁.model) A hω.isNondegenerate L₀.embedding
        L₁.embedding (fun _ x ↦ x)) ∨
    ∃ _ : CompactSpace M, NondegeneratePair (I₀ := L₀.model) (I₁ := L₁.model) A hω.isNondegenerate
      L₀.embedding L₁.embedding (chordFlow A 0)

/-- The constant complete chord of a zero-Hamiltonian datum at an intersection point. -/
def constantChord (A : StripData form) (hA : ∀ t x, A.hamiltonian (t, x) = 0) {L₀ L₁ : Set M}
    {p : M} (hp : p ∈ L₀ ∩ L₁) : HamiltonianChord A L₀ L₁ :=
  ⟨ContinuousMap.const _ p, hp.1, hp.2, contMDiff_const.contMDiffOn, fun t _ ↦ by
    rw [show (fun y ↦ A.hamiltonian (t, y)) = fun _ ↦ 0 from funext (hA t),
      SmoothTwoForm.hamiltonianVectorField_const]
    change mfderiv 𝓘(ℝ) I (fun _ : ℝ ↦ p) t (1 : ℝ) = 0
    rw [mfderiv_const]
    rfl⟩

section Ends

variable {L₀ L₁ : BraneData I M} [L₀.model.Boundaryless] [IsManifold L₀.model ∞ L₀.carrier]
  [L₁.model.Boundaryless] [IsManifold L₁.model ∞ L₁.carrier]

/-- **Endpoint existence at `+∞` in either retained regime.** -/
theorem exists_chord_tendsto_atTop (hω : form.IsSymplectic)
    {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) ∞ ι) (hιe : IsEmbedding ι) {A : StripData form}
    (hreg : EndpointRegime hω A L₀ L₁) (hclosed₀ : IsClosed L₀.support)
    (hclosed₁ : IsClosed L₁.support) {Kc : Set M} (hKc : IsCompact Kc)
    {v : R2 → M} (hv : ContMDiffOn IR I ∞ v closedStrip) (hvK : MapsTo v closedStrip Kc) {R : ℝ}
    (hEq : ∀ z ∈ openStrip, R ≤ z.1 → StripEquationAt A v z)
    (hL₀ : ∀ z ∈ closedStrip, R ≤ z.1 → z.2 = 0 → v z ∈ L₀.support)
    (hL₁ : ∀ z ∈ closedStrip, R ≤ z.1 → z.2 = 1 → v z ∈ L₁.support)
    (hInt : IntegrableOn (stripRawDensity A v) (Ici R ×ˢ Icc (0 : ℝ) 1)) :
    ∃ x : HamiltonianChord A L₀.support L₁.support,
      TendstoUniformlyOn (fun s t ↦ v (s, t)) (fun t ↦ x.val (chordParameter t)) atTop
        (Icc (0 : ℝ) 1) := by
  rcases hreg with ⟨hA, hnd⟩ | ⟨hc, hnd⟩
  · obtain ⟨p, hp, hconv⟩ := exists_tendsto_atTop_of_zeroH hω.isNondegenerate hι hιe hA hnd.1
      hnd.2.1 hclosed₀ hclosed₁ (isDiscrete_of_nondegeneratePair_id hω.isNondegenerate hnd) hKc
      hv hvK hEq hL₀ hL₁ hInt
    exact ⟨constantChord A hA hp, hconv⟩
  · exact exists_chord_tendsto_atTop_of_compact hω hι hιe hnd hclosed₀ hclosed₁ hv hEq hL₀ hL₁ hInt

/-- **Endpoint existence at `-∞` in either retained regime.** -/
theorem exists_chord_tendsto_atBot (hω : form.IsSymplectic)
    {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) ∞ ι) (hιe : IsEmbedding ι) {A : StripData form}
    (hreg : EndpointRegime hω A L₀ L₁) (hclosed₀ : IsClosed L₀.support)
    (hclosed₁ : IsClosed L₁.support) {Kc : Set M} (hKc : IsCompact Kc)
    {v : R2 → M} (hv : ContMDiffOn IR I ∞ v closedStrip) (hvK : MapsTo v closedStrip Kc) {R : ℝ}
    (hEq : ∀ z ∈ openStrip, z.1 ≤ -R → StripEquationAt A v z)
    (hL₀ : ∀ z ∈ closedStrip, z.1 ≤ -R → z.2 = 0 → v z ∈ L₀.support)
    (hL₁ : ∀ z ∈ closedStrip, z.1 ≤ -R → z.2 = 1 → v z ∈ L₁.support)
    (hInt : IntegrableOn (stripRawDensity A v) (Iic (-R) ×ˢ Icc (0 : ℝ) 1)) :
    ∃ x : HamiltonianChord A L₀.support L₁.support,
      TendstoUniformlyOn (fun s t ↦ v (s, t)) (fun t ↦ x.val (chordParameter t)) atBot
        (Icc (0 : ℝ) 1) := by
  rcases hreg with ⟨hA, hnd⟩ | ⟨hc, hnd⟩
  · obtain ⟨p, hp, hconv⟩ := exists_tendsto_atBot_of_zeroH hω.isNondegenerate hι hιe hA hnd.1
      hnd.2.1 hclosed₀ hclosed₁ (isDiscrete_of_nondegeneratePair_id hω.isNondegenerate hnd) hKc
      hv hvK hEq hL₀ hL₁ hInt
    exact ⟨constantChord A hA hp, hconv⟩
  · exact exists_chord_tendsto_atBot_of_compact hω hι hιe hnd hclosed₀ hclosed₁ hv hEq hL₀ hL₁ hInt

end Ends

/-- The continuation equation only depends on the germ of the map. -/
theorem continuationEquationAt_congr {K : ContinuationData form} {u₁ u₂ : R2 → M} {z : R2}
    (h : u₁ =ᶠ[𝓝 z] u₂) : ContinuationEquationAt K u₁ z ↔ ContinuationEquationAt K u₂ z := by
  have h1 : u₁ z = u₂ z := h.eq_of_nhds
  have hs : (mfderiv IR I u₁ z (1, 0) : E) = mfderiv IR I u₂ z (1, 0) :=
    DFunLike.congr_fun (h.mfderiv_eq (I := IR) (I' := I)) (1, 0)
  have ht : (mfderiv IR I u₁ z (0, 1) : E) = mfderiv IR I u₂ z (0, 1) :=
    DFunLike.congr_fun (h.mfderiv_eq (I := IR) (I' := I)) (0, 1)
  rw [continuationEquationAt_iff, continuationEquationAt_iff, hs, ht, h1]

/-- The continuation density only depends on the germ of the map. -/
theorem continuationRawDensity_congr {K : ContinuationData form} {u₁ u₂ : R2 → M} {z : R2}
    (h : u₁ =ᶠ[𝓝 z] u₂) : continuationRawDensity K u₁ z = continuationRawDensity K u₂ z := by
  have h1 : u₁ z = u₂ z := h.eq_of_nhds
  have hs : (mfderiv IR I u₁ z (1, 0) : E) = mfderiv IR I u₂ z (1, 0) :=
    DFunLike.congr_fun (h.mfderiv_eq (I := IR) (I' := I)) (1, 0)
  have ht : (mfderiv IR I u₁ z (0, 1) : E) = mfderiv IR I u₂ z (0, 1) :=
    DFunLike.congr_fun (h.mfderiv_eq (I := IR) (I' := I)) (0, 1)
  rw [continuationRawDensity_eq, continuationRawDensity_eq, hs, ht, h1]

/-- Integrability on a part of the closed strip only depends on its interior part. -/
theorem integrableOn_of_inter_openStrip {f : R2 → ℝ} {S : Set R2} (hS : S ⊆ closedStrip)
    (h : IntegrableOn f (S ∩ openStrip)) : IntegrableOn f S := by
  have hnull : volume (S \ openStrip) = 0 := ae_subset.1 (closedStrip_ae_le_openStrip hS)
  have hzero : IntegrableOn f (S \ openStrip) := by
    rw [IntegrableOn, Measure.restrict_eq_zero.2 hnull]
    exact integrable_zero_measure
  rw [← inter_union_sdiff S openStrip]
  exact h.union hzero

/-- **Complete finite-energy limit levels at their chord ends (generic form).** -/
theorem exists_continuationStrip_of_limitLevel (hω : form.IsSymplectic)
    {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) ∞ ι) (hιe : IsEmbedding ι)
    (K : ContinuationData form) (lower upper : ChordInterval → Set M)
    {ANeg APos : StripData form} {L₀Neg L₁Neg L₀Pos L₁Pos : BraneData I M}
    [L₀Neg.model.Boundaryless] [IsManifold L₀Neg.model ∞ L₀Neg.carrier]
    [L₁Neg.model.Boundaryless] [IsManifold L₁Neg.model ∞ L₁Neg.carrier]
    [L₀Pos.model.Boundaryless] [IsManifold L₀Pos.model ∞ L₀Pos.carrier]
    [L₁Pos.model.Boundaryless] [IsManifold L₁Pos.model ∞ L₁Pos.carrier]
    (hregNeg : EndpointRegime hω ANeg L₀Neg L₁Neg) (hregPos : EndpointRegime hω APos L₀Pos L₁Pos)
    (hclosed₀Neg : IsClosed L₀Neg.support) (hclosed₁Neg : IsClosed L₁Neg.support)
    (hclosed₀Pos : IsClosed L₀Pos.support) (hclosed₁Pos : IsClosed L₁Pos.support)
    (R : ℝ) (hKNeg : K.ExactOnStripData ANeg (Iic (-R))) (hKPos : K.ExactOnStripData APos (Ici R))
    (hlowNeg : ∀ s ≤ -R, lower (stripParameter s) = L₀Neg.support)
    (hupNeg : ∀ s ≤ -R, upper (stripParameter s) = L₁Neg.support)
    (hlowPos : ∀ s, R ≤ s → lower (stripParameter s) = L₀Pos.support)
    (hupPos : ∀ s, R ≤ s → upper (stripParameter s) = L₁Pos.support)
    (hlowStart : lower chordStart = L₀Neg.support) (hupStart : upper chordStart = L₁Neg.support)
    (hlowFinish : lower chordFinish = L₀Pos.support) (hupFinish : upper chordFinish = L₁Pos.support)
    {v : R2 → M} (hv : ContMDiffOn IR I ∞ v closedStrip)
    (hEq : ∀ z ∈ openStrip, ContinuationEquationAt K v z)
    (hlower : ∀ z ∈ closedStrip, z.2 = 0 → v z ∈ lower (stripParameter z.1))
    (hupper : ∀ z ∈ closedStrip, z.2 = 1 → v z ∈ upper (stripParameter z.1))
    (hcpt : IsCompact (closure (v '' closedStrip)))
    (hfin : IntegrableOn (continuationRawDensity K v) openStrip) :
    ∃ (xNeg : HamiltonianChord ANeg L₀Neg.support L₁Neg.support)
      (xPos : HamiltonianChord APos L₀Pos.support L₁Pos.support)
      (u : ContinuationStrip K lower upper xPos.val xNeg.val),
      TendstoUniformlyOn (fun s t ↦ v (s, t)) (fun t ↦ xNeg.val (chordParameter t)) atBot
          (Icc (0 : ℝ) 1) ∧
        TendstoUniformlyOn (fun s t ↦ v (s, t)) (fun t ↦ xPos.val (chordParameter t)) atTop
          (Icc (0 : ℝ) 1) ∧
        (∀ z ∈ closedStrip, stripMap u.map z = v z) ∧
        (∀ z ∈ openStrip, continuationDensity K u.map z = continuationRawDensity K v z) ∧
        u.energy = ∫ z in openStrip, continuationRawDensity K v z := by
  have hvK : MapsTo v closedStrip (closure (v '' closedStrip)) :=
    fun z hz ↦ subset_closure (mem_image_of_mem v hz)
  -- the two tails
  have hIntPos : IntegrableOn (stripRawDensity APos v) (Ici R ×ˢ Icc (0 : ℝ) 1) := by
    refine integrableOn_of_inter_openStrip (fun z hz ↦ hz.2) ?_
    refine (hfin.mono_set inter_subset_right).congr_fun (fun z hz ↦ ?_)
      ((measurableSet_Ici.prod measurableSet_Icc).inter
        (isOpen_Ioo.preimage continuous_snd).measurableSet)
    exact density_of_exactOnStripData hKPos v hz.1.1
  have hIntNeg : IntegrableOn (stripRawDensity ANeg v) (Iic (-R) ×ˢ Icc (0 : ℝ) 1) := by
    refine integrableOn_of_inter_openStrip (fun z hz ↦ hz.2) ?_
    refine (hfin.mono_set inter_subset_right).congr_fun (fun z hz ↦ ?_)
      ((measurableSet_Iic.prod measurableSet_Icc).inter
        (isOpen_Ioo.preimage continuous_snd).measurableSet)
    exact density_of_exactOnStripData hKNeg v hz.1.1
  obtain ⟨xPos, hxPos⟩ := exists_chord_tendsto_atTop hω hι hιe hregPos hclosed₀Pos hclosed₁Pos hcpt hv hvK
    (fun z hz hzR ↦ stripEquationAt_of_exactOnStripData hKPos hzR (hEq z hz))
    (fun z hz hzR h0 ↦ hlowPos z.1 hzR ▸ hlower z hz h0)
    (fun z hz hzR h1 ↦ hupPos z.1 hzR ▸ hupper z hz h1) hIntPos
  obtain ⟨xNeg, hxNeg⟩ := exists_chord_tendsto_atBot hω hι hιe hregNeg hclosed₀Neg hclosed₁Neg hcpt hv hvK
    (fun z hz hzR ↦ stripEquationAt_of_exactOnStripData hKNeg hzR (hEq z hz))
    (fun z hz hzR h0 ↦ hlowNeg z.1 hzR ▸ hlower z hz h0)
    (fun z hz hzR h1 ↦ hupNeg z.1 hzR ▸ hupper z hz h1) hIntNeg
  -- the native square
  obtain ⟨W, hW, hWbot, hWtop⟩ := exists_square_of_chords hv.continuousOn hxNeg hxPos
  have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hWv (z : R2) (hz : z ∈ openStrip) : stripMap W =ᶠ[𝓝 z] v := by
    filter_upwards [hopen.mem_nhds hz] with y hy
    exact hW y (Ioo_subset_Icc_self hy)
  have h0 : chordParameter 0 = chordStart := by ext; simp [chordParameter, projIcc]
  have h1 : chordParameter 1 = chordFinish := by ext; simp [chordParameter, projIcc]
  have hside (σ : ChordInterval) (b : ChordInterval) (hb : b = chordStart ∨ b = chordFinish) :
      (σ = chordStart ∧ W (σ, b) = xNeg.val b) ∨ (σ = chordFinish ∧ W (σ, b) = xPos.val b) ∨
        ∃ r : ℝ, σ = stripParameter r ∧ W (σ, b) = v (r, (b : ℝ)) := by
    obtain ⟨e, rfl⟩ := NativeInterface.V2.stripEndHomeomorph.surjective σ
    induction e using EReal.rec with
    | bot =>
      left
      rw [NativeInterface.V2.stripEndHomeomorph_bot]
      exact ⟨rfl, hWbot b⟩
    | top =>
      right; left
      rw [NativeInterface.V2.stripEndHomeomorph_top]
      exact ⟨rfl, hWtop b⟩
    | coe r =>
      right; right
      refine ⟨r, NativeInterface.V2.stripEndHomeomorph_coe r, ?_⟩
      rw [NativeInterface.V2.stripEndHomeomorph_coe]
      have hb' : ((r, (b : ℝ)) : R2) ∈ closedStrip := b.property
      rw [← hW _ hb']
      change W (stripParameter r, b) = W (stripParameter r, chordParameter (b : ℝ))
      rw [chordParameter_coe]
  let u : ContinuationStrip K lower upper xPos.val xNeg.val :=
    { map := W
      atOutput := hWbot
      atInput := hWtop
      atLower := by
        intro σ
        rcases hside σ chordStart (Or.inl rfl) with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨r, rfl, h⟩
        · rw [h, hlowStart]; exact xNeg.property.1
        · rw [h, hlowFinish]; exact xPos.property.1
        · rw [h]
          exact hlower (r, 0) ⟨le_rfl, zero_le_one⟩ rfl
      atUpper := by
        intro σ
        rcases hside σ chordFinish (Or.inr rfl) with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨r, rfl, h⟩
        · rw [h, hupStart]; exact xNeg.property.2.1
        · rw [h, hupFinish]; exact xPos.property.2.1
        · rw [h]
          exact hupper (r, 1) ⟨zero_le_one, le_rfl⟩ rfl
      smooth := hv.congr (fun z hz ↦ hW z hz)
      equation := by
        intro z hz
        have h := (continuationEquationAt_iff K (stripMap W) z).1
          ((continuationEquationAt_congr (hWv z hz)).2 (hEq z hz))
        exact h
      finiteEnergy := by
        refine hfin.congr_fun (fun z hz ↦ ?_) hopen.measurableSet
        rw [continuationDensity_eq_continuationRawDensity]
        exact (continuationRawDensity_congr (hWv z hz)).symm }
  have hdens (z : R2) (hz : z ∈ openStrip) :
      continuationDensity K u.map z = continuationRawDensity K v z := by
    rw [continuationDensity_eq_continuationRawDensity]
    exact continuationRawDensity_congr (hWv z hz)
  refine ⟨xNeg, xPos, u, hxNeg, hxPos, hW, hdens, ?_⟩
  change (∫ z in openStrip, continuationDensity K W z) = _
  exact setIntegral_congr_fun hopen.measurableSet hdens

end JainFirst.Unconditional.ContinuationChordEnds
