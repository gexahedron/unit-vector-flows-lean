module

public import JainFirst.Pairwise.CobordismFixedBoundaryCommonEndJets
import all JainFirst.Native.GluingConstantStrip

/-!
# One geometric decay rate for the finite actual zero-H end carrier

No strip-dependent rate enters the finite minimum; only the individual
readout bounds and entry cuts remain strip dependent. This theorem does
not assert uniform Fredholm estimates on any compact core or bound the
entry cuts over a sequence approaching a broken configuration.
-/

@[expose] public noncomputable section

open Filter Manifold Module Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {A : StripData form} {j₀ : N₀ → M} {j₁ : N₁ → M}

local notation "Ch" => (HamiltonianChord A (range j₀) (range j₁))
set_option quotPrecheck false in
local notation "Transverse" p:max q:max => IsCompl (LinearMap.range (mfderiv I₀ I j₀ p).toLinearMap)
  (LinearMap.range (mfderiv I₁ I j₁ q).toLinearMap)

/-- A finite collection of transverse image points supplies a single
positive exponent in every chart readout on either side of every
incident genuine strip. The collection can be smaller than the full
chord carrier. -/
theorem exists_cobordismFixedBoundary_finiteEnd_uniformReadoutJets
    (hω : form.IsSymplectic) (hJ₀ : form.Compatible (A.complexStructure.freezeSmooth 0))
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    {D : Type} [Finite D] (p : D → N₀) (q : D → N₁)
    (hx : ∀ d, j₀ (p d) = j₁ (q d)) (hTrans : ∀ d, Transverse (p d) (q d)) :
    ∃ γ > (0 : ℝ), ∀ (d : D) (out : Bool) {input output : Ch} (u : Strip A input output)
      (_h₀ : j₀ (p d) = (if out then output else input).val chordStart),
      CobordismFixedBoundaryEndReadoutJets I (stripMap u.map)
        ((if out then output else input).val chordStart) out γ := by
  classical
  choose r hr hDecay using fun (i : D × Bool) ↦
    exists_cobordismFixedBoundary_common_actualEndReadoutJets hω hJ₀ hL₀ hL₁ hZero i.2
      (hx i.1) (hTrans i.1)
  let : Fintype D := Fintype.ofFinite D
  by_cases h : (Finset.univ : Finset (D × Bool)).Nonempty
  · let γ := Finset.univ.inf' h r
    refine ⟨γ, (Finset.lt_inf'_iff h).2 (fun i _ ↦ hr i), ?_⟩
    intro d out input output u h₀
    exact (hDecay (d, out) u h₀).of_le (Finset.inf'_le r (Finset.mem_univ (d, out)))
  · exact ⟨1, one_pos, fun d out ↦ (h ⟨(d, out), Finset.mem_univ _⟩).elim⟩

/-- For the finite true zero-H chord carrier of the fixed-boundary pair,
the common rate is selected before all ordered chords, strips and both
ends. Transversality is that of the literal two embeddings at each
actual chord value. -/
theorem exists_cobordismFixedBoundary_uniform_actualEndReadoutJets
    (hω : form.IsSymplectic) (hJ₀ : form.Compatible (A.complexStructure.freezeSmooth 0))
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    (hFinite : Finite Ch)
    (hTrans : ∀ (g : Ch) (p : N₀) (q : N₁),
      j₀ p = g.val chordStart → j₁ q = g.val chordStart → Transverse p q) :
    ∃ γ > (0 : ℝ), ∀ (input output : Ch) (u : Strip A input output) (out : Bool),
      CobordismFixedBoundaryEndReadoutJets I (stripMap u.map)
        ((if out then output else input).val chordStart) out γ := by
  classical
  have h₀ (g : Ch) : ∃ p, j₀ p = g.val chordStart := g.property.1
  have h₁ (g : Ch) : ∃ q, j₁ q = g.val chordStart := by
    obtain ⟨q, hq⟩ := g.property.2.1
    exact ⟨q, hq.trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero g chordFinish)⟩
  choose p hp using h₀
  choose q hq using h₁
  let : Finite Ch := hFinite
  obtain ⟨γ, hγ, hJets⟩ := exists_cobordismFixedBoundary_finiteEnd_uniformReadoutJets
    hω hJ₀ hL₀ hL₁ hZero p q (fun g ↦ (hp g).trans (hq g).symm)
    (fun g ↦ hTrans g (p g) (q g) (hp g) (hq g))
  refine ⟨γ, hγ, fun input output u out ↦ ?_⟩
  exact hJets (if out then output else input) out u (hp (if out then output else input))

end JainFirst.Pairwise
