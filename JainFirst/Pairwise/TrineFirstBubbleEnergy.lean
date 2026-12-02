module

public import JainFirst.Pairwise.TrineEquatorDiscArea
public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoTameBounds
public import JainFirst.HamiltonianFirstBubble
public import JainFirst.Floer.ScaledStripData
public import JainFirst.Native.BlockC2Bubbles
public import JainFirst.Native.BlockGDiscCoordinates
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph

/-!
# Sharp actual first-bubble energy on the native trine pair

Actual discs on both literal labels cost at least `2π` for every tame frozen
structure. Actual spheres cost at least `4π`. These bounds apply to the physical
first-bubble witness extracted from the original native strips, so a uniform
energy bound below `2π` excludes positive concentration mass at every finite
boundary point. No compactness or recursive tree conclusion is asserted.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp [Complex.finrank_real_complex]⟩

/-- The actual lower native label has the sharp disc bound for every tame
structure. Its support is definitionally the trine used by the period theorem. -/
theorem globalTrineTame_two_pi_le_disc_area
    {Q : SmoothAlmostComplexStructure triangleModel TrineProduct}
    (hQ : trineProductForm.Tames Q)
    (u : HolomorphicDisc triangleModel globalTrine Q) (hu : u.val.Nonconstant) :
    2 * Real.pi ≤ u.val.area trineProductForm :=
  triangleTame_two_pi_le_disc_area hQ u hu

/-- The actual native ambient sphere area has the sharp all-tame-structure bound. -/
theorem globalTrineProductTame_four_pi_le_sphere_area
    {Q : SmoothAlmostComplexStructure triangleModel TrineProduct}
    (hQ : trineProductForm.Tames Q) (u : HolomorphicSphere Q)
    (hu : ∃ x y, u.val x ≠ u.val y) :
    4 * Real.pi ≤ u.area trineProductForm :=
  triangleTame_four_pi_le_sphere_area hQ u hu

/-- Both actual native labels share the same numerical disc cost, without a
product-structure assumption on the frozen target equation. -/
theorem nativeTrineLabelTame_two_pi_le_disc_area (upper : Bool)
    {Q : SmoothAlmostComplexStructure triangleModel TrineProduct}
    (hQ : trineProductForm.Tames Q)
    (u : HolomorphicDisc triangleModel (if upper then globalEquators else globalTrine) Q)
    (hu : u.val.Nonconstant) :
    2 * Real.pi ≤ u.val.area trineProductForm := by
  cases upper with
  | false => exact globalTrineTame_two_pi_le_disc_area hQ u hu
  | true => exact globalEquatorTame_two_pi_le_disc_area hQ u hu

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {P : StripData trineProductForm}
  {input output : HamiltonianChord P globalTrine globalEquators}
  {u : ℕ → Strip P input output} {e : TrineProduct → W}
  {upper : Bool} {z₀ : ℂ} {A : ℝ}

/-- Every actual physical first component of this native pair costs at least
`2π`. Its frozen structure is tamed by the native datum itself. -/
theorem trinePhysicalFirstBubble_two_pi_le_area
    (w : PhysicalFirstBubbleWitness u e upper z₀ A) :
    2 * Real.pi ≤ w.component.area trineProductForm := by
  have hQ := P.freezeSmooth_tames (if upper then 1 else 0)
  cases hcomponent : w.component with
  | inl s =>
      have hnc : ∃ x y, s.val x ≠ s.val y := by
        simpa only [hcomponent, PhysicalFirstBubbleComponent.Nonconstant] using w.nonconstant
      have hs := globalTrineProductTame_four_pi_le_sphere_area hQ s hnc
      have htwo : 2 * Real.pi ≤ s.area trineProductForm :=
        (by linarith [Real.pi_pos] : 2 * Real.pi ≤ 4 * Real.pi).trans hs
      simpa only [hcomponent, PhysicalFirstBubbleComponent.area] using htwo
  | inr d =>
      have hnc : d.val.Nonconstant := by
        simpa only [hcomponent, PhysicalFirstBubbleComponent.Nonconstant] using w.nonconstant
      have hd := nativeTrineLabelTame_two_pi_le_disc_area upper hQ d hnc
      simpa only [hcomponent, PhysicalFirstBubbleComponent.area] using hd

/-- The concrete nested three-sphere target has a finite-dimensional ambient
embedding with the injective derivative needed by actual first-bubble extraction. -/
private def trineBubbleEmbedding : TrineProduct → Fin 3 → Vec3 :=
  Native.Slice.Block.blockAmbient ∘ Native.BlockG.triangleCoordinates.symm

private theorem trineBubbleEmbedding_isEmbedding : IsEmbedding trineBubbleEmbedding :=
  Native.Slice.Block.blockAmbient_isEmbedding.comp
    Native.BlockG.triangleCoordinates.symm.toHomeomorph.isEmbedding

private theorem trineBubbleEmbedding_isImmersion :
    IsImmersion triangleModel 𝓘(ℝ, Fin 3 → Vec3) ∞ trineBubbleEmbedding := by
  change IsImmersion triangleModel 𝓘(ℝ, Fin 3 → Vec3) ∞
    (Native.Slice.Block.blockAmbient ∘ Native.BlockG.triangleCoordinates.symm)
  apply (Native.Slice.Block.blockAmbient_smooth.comp
    Native.BlockG.triangleCoordinates.symm.contMDiff).isImmersion_of_injective_mfderiv (by simp)
  intro p v w h
  apply (Native.BlockG.triangleCoordinates.symm.isInvertible_mfderiv (by simp)).injective
  apply Native.Slice.Block.blockAmbient_isImmersion.mfderiv_injective (by simp)
    (Native.BlockG.triangleCoordinates.symm p)
  exact (mfderiv_comp_apply p
    (Native.Slice.Block.blockAmbient_smooth.mdifferentiable (by simp) _)
    (Native.BlockG.triangleCoordinates.symm.mdifferentiable (by simp) p) v).symm.trans
      (h.trans (mfderiv_comp_apply p
        (Native.Slice.Block.blockAmbient_smooth.mdifferentiable (by simp) _)
        (Native.BlockG.triangleCoordinates.symm.mdifferentiable (by simp) p) w))

/-- A fixed actual native pair datum with energy uniformly below `2π` cannot
have positive original-density concentration at either finite closed edge point.
All target-embedding and compact boundary-label geometry is discharged here. -/
theorem not_trine_boundary_concentration_of_energy_lt_two_pi
    (u : ℕ → Strip P input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hsmall : A < 2 * Real.pi) (upper : Bool) {z₀ : ℂ}
    (hz₀ : z₀.im = if upper then 1 else 0) :
    ¬ ∃ δ > 0, ∀ r > 0, ∀ᶠ n in atTop,
      δ ≤ ∫ z in ball z₀ r ∩ complexStrip, (u n).complexDensity z := by
  rintro ⟨δ, hδ, hmass⟩
  have hfirst : Nonempty (PhysicalFirstBubbleWitness u trineBubbleEmbedding upper z₀ A) := by
    cases upper with
    | false =>
        exact exists_physicalFirstBubble_of_boundary_concentration isSymplectic_trineProductForm
          trineBubbleEmbedding_isEmbedding trineBubbleEmbedding_isImmersion
          isLagrangianEmbedding_trineLevel false range_globalTrineEmbedding.symm
          u hz₀ hδ hmass hA
    | true =>
        let : IsManifold (𝓡 1) ∞ Circle := IsManifold.of_le (n := ω) (by simp)
        let : IsManifold ((𝓡 1).prod (𝓡 1)) ∞ (Circle × Circle) :=
          IsManifold.prod Circle Circle
        let : IsManifold ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) ∞
            (Circle × (Circle × Circle)) := IsManifold.prod Circle (Circle × Circle)
        exact exists_physicalFirstBubble_of_boundary_concentration isSymplectic_trineProductForm
          trineBubbleEmbedding_isEmbedding trineBubbleEmbedding_isImmersion
          globalTorusParam_lagrangian true range_globalTorusParam.symm
          u hz₀ hδ hmass hA
  obtain ⟨w⟩ := hfirst
  exact (not_lt_of_ge (trinePhysicalFirstBubble_two_pi_le_area w))
    (w.area_le.trans_lt hsmall)

/-- In particular, the `π` energy window has no finite boundary concentration
for the actual fixed native datum, with arbitrary tame frozen structures. -/
theorem not_trine_boundary_concentration_of_energy_le_pi
    (u : ℕ → Strip P input output) (hA : ∀ n, (u n).energy ≤ Real.pi)
    (upper : Bool) {z₀ : ℂ} (hz₀ : z₀.im = if upper then 1 else 0) :
    ¬ ∃ δ > 0, ∀ r > 0, ∀ᶠ n in atTop,
      δ ≤ ∫ z in ball z₀ r ∩ complexStrip, (u n).complexDensity z :=
  not_trine_boundary_concentration_of_energy_lt_two_pi u hA
    (by linarith [Real.pi_pos]) upper hz₀

end JainFirst.Pairwise.TrineAmbient
