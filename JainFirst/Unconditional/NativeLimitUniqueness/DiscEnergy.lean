module

public import JainFirst.Unconditional.DiscNativeConvergence.Main
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscEnergyCore

/-!
# Energy capture on the same native disc reading

The nodes and scales below are the fields of the supplied `StripDiscReading`.
They are not reselected.  Its physical chart jets imply convergence of the
original Hamiltonian energy on every compact rescaled core.  Exhausting the
same half-plane disc and using its total-energy clause then removes all mass
outside a shrinking physical ball about the actual moving node.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open Floer Floer.V4 StripCompactness NativeDiscFacePreglue
  DiscNativeConvergence DiscCollarPreglueCloseness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "HP" => boundaryHalfPlane

/-- The published real strip insertion and its complex affine chart agree. -/
theorem boundaryAffine_real_read (upper : Bool) (s ε : ℝ) (z : ℂ) :
    ((boundaryAffine upper s ε z).re, (boundaryAffine upper s ε z).im) =
      rescaledPoint upper s ε z := by
  cases upper <;> simp [boundaryAffine, rescaledPoint, mul_re, mul_im]

section Energy

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool} {v : ℂ → M} {area : ℝ}
  {w : ℕ → {u : Strip A x x // u.Nonstationary}}

/-- Every fixed compact core of the actual retained disc reading captures
exactly the area of that same limiting disc on that core.  The integral on
the left is the original Hamiltonian density on the moving physical image. -/
theorem discReading_coreMass_tendsto
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (R : StripDiscReading I x upper v area w)
    (hv : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ v HP)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ HP) :
    Tendsto (fun n ↦ ∫ z in boundaryAffine upper (R.node n) (R.scale n) '' K,
      (w n).val.complexDensity z) atTop
      (𝓝 (∫ z in K, boundaryAreaDensity form v HP z)) := by
  have hread (n : ℕ) (z : ℂ) :
      (w n).val.complexMap (boundaryAffine upper (R.node n) (R.scale n) z) =
        stripMap (w n).val.map (rescaledPoint upper (R.node n) (R.scale n) z) := by
    change stripMap (w n).val.map
      ((boundaryAffine upper (R.node n) (R.scale n) z).re,
        (boundaryAffine upper (R.node n) (R.scale n) z).im) = _
    rw [boundaryAffine_real_read]
  exact physicalDisc_coreMass_tendsto hω he he' (fun n ↦ (w n).val) upper R.node R.scale
    R.scale_pos R.scale_tendsto hv
    (by simpa only [hread] using R.disc_conv.1)
    (by simpa only [hread, Function.comp_def] using R.disc_conv.2) hK hKS

/-- Every prescribed mass tolerance is attained outside a shrinking ball
at the same moving node of the original reading.  No further subsequence,
node, disc representative, scale, or Hamiltonian datum is chosen. -/
theorem discReading_exteriorMass_small
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (R : StripDiscReading I x upper v area w)
    (hv : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ v HP)
    (hI : IntegrableOn (boundaryAreaDensity form v HP) HP)
    (harea : (∫ z in HP, boundaryAreaDensity form v HP z) = area) :
    ∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ S : Set ℂ,
      S ⊆ (closedBall (boundaryAffine upper (R.node n) 1 0) (R.scale n * radius))ᶜ →
      (∫ z in S, (w n).val.complexDensity z) < η := by
  have hread (n : ℕ) (z : ℂ) :
      (w n).val.complexMap (boundaryAffine upper (R.node n) (R.scale n) z) =
        stripMap (w n).val.map (rescaledPoint upper (R.node n) (R.scale n) z) := by
    change stripMap (w n).val.map
      ((boundaryAffine upper (R.node n) (R.scale n) z).re,
        (boundaryAffine upper (R.node n) (R.scale n) z).im) = _
    rw [boundaryAffine_real_read]
  exact physicalDisc_exteriorMass_small hω he he' (fun n ↦ (w n).val) upper R.node R.scale
    R.scale_pos R.scale_tendsto hv
    (by simpa only [hread] using R.disc_conv.1)
    (by simpa only [hread, Function.comp_def] using R.disc_conv.2) hI harea R.energy

end Energy

end JainFirst.Unconditional.NativeLimitUniqueness
