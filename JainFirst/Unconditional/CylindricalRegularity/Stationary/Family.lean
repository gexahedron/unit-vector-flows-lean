module

public import JainFirst.Unconditional.CylindricalRegularity.Stationary.Realization
public import JainFirst.Unconditional.CylindricalRegularity.Stationary.ConstantModel
public import JainFirst.Pairwise.CobordismFixedBoundaryFamilyUniformWeightFredholm

/-!
# S1, part G3: every stationary strip of an admissible zero-H family is regular below one cap

Agent `sta` (5 Dec 2026), package S1 of `research/agents/cyl_regularity/survey/PLAN.md`; manuscript regularity
paragraph (lines 2643–2758 of `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`), "stationary strips by
the constant model": at a stationary strip the linearization is the translation-invariant end operator of the
chord, which is invertible for weights below the end gap.

* `surjective_stripJetOperator_of_planes_eq`: an invertible jet operator on equal planes is onto.
* `exists_stationaryRegular_cap` (generic): for a family of zero-H data over a fixed baseline, with literal
  Lagrangian embedded sides `j₀`, `j₁`, a finite transverse carrier covering the chords of every member, and a
  closed frozen set avoided by the carrier on which every member equals the baseline — exactly the hypotheses of
  the proved family Fredholm theorem `exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm` — there
  is one cap `β > 0` such that for every weight `0 < δ < β`, every stationary strip of every member is regular in a
  realized native chart with the two literal embedding branes.

Proof: the cap is the minimum of the family Fredholm window and the physical end-weight window of
`exists_cobordismFixedBoundary_family_finite_physicalEndpointWeights` (inverse of the end model
`∂ₛ + J(t, x) ∂ₜ` on the physical endpoint planes, at every carrier point, uniform in the member). A stationary
strip is constant at its chord point (`map_eq_of_not_nonstationary`); in its identity frame the original weighted
section supplied by the family Fredholm theorem has the end symbol (`centreSymbol_ae_of_constant`) on the physical
endpoint planes (`tracePlanes_constantFrame`), so its linearization **is** the invertible end model; G1
(`actualStripStateRegular_of_surjective_linearization`) realizes the chart.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CylindricalRegularity.Stationary

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Pairwise

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance stationaryFamilyFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- An invertible jet operator on planes `Q` is onto on any equal planes `P`. -/
theorem surjective_stripJetOperator_of_planes_eq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P Q : Bool → ℝ → Submodule ℝ V} (h : P = Q) {δ : ℝ} {S : Lp (V × V × V →L[ℝ] V) ∞ ν}
    (hQ : (stripJetOperator δ Q 4 S).IsInvertible) : Surjective (stripJetOperator δ P 4 S) := by
  subst h
  obtain ⟨e, he⟩ := hQ
  rw [← he]
  exact e.surjective

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {A : StripData form}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}

/-- **G3 (generic).** A family of zero-Hamiltonian data over the baseline `A`, with literal Lagrangian embedded
sides `j₀`, `j₁` (ranges `L₀`, `L₁`), a finite transverse carrier `p, q` covering the chords of every member, and
a closed frozen set `K` avoided by the carrier, outside which every member equals the baseline: one cap `β > 0`
such that for every weight `0 < δ < β`, every **stationary** strip of every member is regular in a realized native
chart with the two literal embedding branes. -/
theorem exists_stationaryRegular_cap
    (hω : form.IsSymplectic) (hJ₀ : form.Compatible (A.complexStructure.freezeSmooth 0))
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hi : ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I i x v‖ = ‖tangentSpaceCastModel I x v‖)
    {L₀ L₁ : Set M} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    {Λ D : Type} [Finite D] (family : Λ → StripData form)
    (hZero : ∀ k t y, (family k).hamiltonian (t, y) = 0)
    (p : D → N₀) (q : D → N₁) (hx : ∀ d, j₀ (p d) = j₁ (q d))
    (hTrans : ∀ d, IsCompl (LinearMap.range (mfderiv I₀ I j₀ (p d)).toLinearMap)
      (LinearMap.range (mfderiv I₁ I j₁ (q d)).toLinearMap))
    (hCover : ∀ k (g : HamiltonianChord (family k) L₀ L₁), ∃ d : D, j₀ (p d) = g.val chordStart)
    {K : Set (ℝ × M)} (hK : IsClosed K)
    (hEnd : ∀ d t, t ∈ Icc (0 : ℝ) 1 → (t, j₀ (p d)) ∉ K)
    (hFrozen : ∀ k z, z ∉ K →
      (family k).complexStructure.tangentEndomorphism z = A.complexStructure.tangentEndomorphism z) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β → ∀ k {input output : HamiltonianChord (family k) L₀ L₁}
      (u : Strip (family k) input output), ¬ u.Nonstationary →
      ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane j₀)
        (cobordismFixedBoundary_embeddingBrane j₁) δ u := by
  subst hRange₀ hRange₁
  obtain ⟨r, hr, η, hη, -, hFam⟩ := exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm
    (i := i) hω hJ₀ hL₀ hL₁ family hZero p q hx hTrans hCover hK hEnd hFrozen
  obtain ⟨η', hη', hModel⟩ := exists_cobordismFixedBoundary_family_finite_physicalEndpointWeights
    hω hJ₀ hL₀ hL₁ family p q hx hTrans (fun k d t ht ↦ hFrozen k (t, j₀ (p d)) (hEnd d t ht))
  refine ⟨min η η', lt_min hη hη', ?_⟩
  intro δ hδ hδβ k input output u hu
  have hconst : ∀ q, u.map q = input.val chordStart := map_eq_of_not_nonstationary (hZero k) u hu
  obtain ⟨d, hd⟩ := hCover k input
  obtain ⟨-, hF⟩ := hFam k u
  obtain ⟨T, _, hC⟩ := hF (constantFrame i u.map (input.val chordStart) hconst)
    (constantFrame_common i u.map (input.val chordStart) hconst)
    (fun b ↦ constantFrame_profile i u.map (input.val chordStart) hconst b
      (fun s ↦ (Real.exp_pos _).le))
  obtain ⟨C, -, hZeroSec, -, hDeriv, -⟩ := hC δ hδ.le (hδβ.trans_le (min_le_left _ _))
  obtain ⟨S, hS⟩ := hModel d
  obtain ⟨hSym, hInv⟩ := hS k
  have hI := (hInv δ (by rw [abs_of_pos hδ]; exact hδβ.trans_le (min_le_right _ _))).1
  have hSymbol : C.centreSymbol = S := by
    apply Lp.ext
    filter_upwards [centreSymbol_ae_of_constant (hZero k) u hconst C, hSym] with z h1 h2
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [h1, h2, hd]
  have hPlanes := tracePlanes_constantFrame i j₀ j₁ u.map (input.val chordStart) hconst
    u.atLower u.atUpper hd ((hx d).symm.trans hd)
  have hOnto : Surjective C.linearization := by
    rw [C.linearization_eq_centreSymbol, hSymbol]
    exact surjective_stripJetOperator_of_planes_eq hPlanes hI
  exact actualStripStateRegular_of_surjective_linearization (hZero k) hi hδ C hZeroSec hDeriv hOnto

end JainFirst.Unconditional.CylindricalRegularity.Stationary
