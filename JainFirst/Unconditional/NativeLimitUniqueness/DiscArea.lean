module

public import JainFirst.Unconditional.NativeLimitUniqueness.DiscEnergy
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscAreaCore
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.MarkedDiscArea

/-!
# Positive captured mass of the original marked disc

The limiting density is evaluated in the original Cayley chart at the
disc's own marked point.  Its integral is the area of that same disc.
Combining this identity with native compact-core convergence supplies a
positive mass in one retained shrinking ball, with no change of reading.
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

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool} {v : ℂ → M} {area : ℝ}
  {w : ℕ → {u : Strip A x x // u.Nonstationary}}

/-- Positive disc area is captured inside one physical shrinking ball
whose centre and scale remain the fields of the supplied native reading. -/
theorem discReading_positiveCore
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (R : StripDiscReading I x upper v area w)
    (hv : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ v HP)
    (hI : IntegrableOn (boundaryAreaDensity form v HP) HP)
    (harea : (∫ z in HP, boundaryAreaDensity form v HP z) = area)
    (hpos : 0 < area) :
    ∃ radius > (0 : ℝ), ∀ᶠ n in atTop,
      area / 2 ≤ ∫ z in closedBall (boundaryAffine upper (R.node n) 1 0)
        (R.scale n * radius), (w n).val.complexDensity z := by
  have hread (n : ℕ) (z : ℂ) :
      (w n).val.complexMap (boundaryAffine upper (R.node n) (R.scale n) z) =
        stripMap (w n).val.map (rescaledPoint upper (R.node n) (R.scale n) z) := by
    change stripMap (w n).val.map
      ((boundaryAffine upper (R.node n) (R.scale n) z).re,
        (boundaryAffine upper (R.node n) (R.scale n) z).im) = _
    rw [boundaryAffine_real_read]
  exact physicalDisc_positiveCore hω he he' (fun n ↦ (w n).val) upper R.node R.scale
    R.scale_pos R.scale_tendsto hv
    (by simpa only [hread] using R.disc_conv.1)
    (by simpa only [hread, Function.comp_def] using R.disc_conv.2) hI harea hpos

/-- The marked half-plane chart supplies every area hypothesis of native
energy capture, without selecting another disc representative. -/
theorem originalMarkedDiscReading_positiveCore
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (d : AttachedDisc x upper)
    (R : StripDiscReading I x upper
      (fun z ↦ d.disc ((d.mark : ℂ) * standardCayley z)) (d.disc.area form) w)
    (hpos : 0 < d.disc.area form) :
    ∃ radius > (0 : ℝ), ∀ᶠ n in atTop,
      d.disc.area form / 2 ≤ ∫ z in closedBall (boundaryAffine upper (R.node n) 1 0)
        (R.scale n * radius), (w n).val.complexDensity z := by
  obtain ⟨hv, hI, harea⟩ := actualMarkedDisc_halfPlane_smooth_area (form := form) d
  exact discReading_positiveCore hω he he' R hv hI harea hpos

/-- The same marked disc and the same retained reading control every
original-energy set outside the shrinking physical core. -/
theorem originalMarkedDiscReading_exteriorMass_small
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (d : AttachedDisc x upper)
    (R : StripDiscReading I x upper
      (fun z ↦ d.disc ((d.mark : ℂ) * standardCayley z)) (d.disc.area form) w) :
    ∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ S : Set ℂ,
      S ⊆ (closedBall (boundaryAffine upper (R.node n) 1 0) (R.scale n * radius))ᶜ →
      (∫ z in S, (w n).val.complexDensity z) < η := by
  obtain ⟨hv, hI, harea⟩ := actualMarkedDisc_halfPlane_smooth_area (form := form) d
  exact discReading_exteriorMass_small hω he he' R hv hI harea

end JainFirst.Unconditional.NativeLimitUniqueness
