module

public import JainFirst.PaperFaithful.Pearl.MixedPSSCapClass
public import JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl.MixedPSSChordFilling
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers

/-! An elementary mixed PSS configuration has one actual perturbed cap
and one ordinary Morse ray attached at its specified boundary mark. -/

public noncomputable section

open CategoryTheory Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl.MixedPSS

open Floer
open JainFirst.PaperFaithful.Pearl2.MorseCarriers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

/-- Morse time follows the ordinary cohomological convention. -/
@[expose] def rayDomain (out : Bool) : Set ℝ := if out then Ici 0 else Iic 0

/-- At a chord output the ordinary ray tends to the input critical point
at positive Morse time. At a chord input it tends to the output at negative time. -/
@[expose] def rayFilter (out : Bool) : Filter ℝ := if out then atTop else atBot

theorem zero_mem_rayDomain (out : Bool) : 0 ∈ rayDomain out := by cases out <;> simp [rayDomain]

private theorem rayDomain_preconnected (out : Bool) : _root_.IsPreconnected (rayDomain out) := by
  cases out
  · exact isPreconnected_Iic
  · exact isPreconnected_Ici

private theorem rayDomain_mem_rayFilter (out : Bool) : rayDomain out ∈ rayFilter out := by
  cases out
  · exact Iic_mem_atBot _
  · exact Ici_mem_atTop _

variable {E H M O F B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B] [ChartedSpace F B]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  (d : PolygonDomain 0) (out : Bool) (P : StripData form) (hJ : form.Compatible J)
  (L : O → Set M) (a : O) (g : HamiltonianChord P (L a) (L a))
  (e : B ≃ₜ L a) {f : B → ℝ} (X : (p : B) → TangentSpace 𝓘(ℝ,F) p)
  (x : criticalPoints 𝓘(ℝ,F) f)

/-- Evaluation at the genuine fixed mark in the chosen parametrization
of the original brane. -/
def node (u : FilledSolution d out P hJ (L a) g) : B :=
  e.symm (attachment d out P hJ (L a) g u.solution)

/-- The filled mixed map and the actual ordinary ray from its marked value.
Both pieces are pinned to the given generators. -/
structure Configuration where
  filled : FilledSolution d out P hJ (L a) g
  ray : HalfTrajectory X (rayDomain out) (zero_mem_rayDomain out) (rayFilter out)
    (node d out P hJ L a g e filled) x.val

/-- Pearl input, selected Floer chord output. -/
abbrev ForwardConfiguration := Configuration d true P hJ L a g e X x

/-- Selected Floer chord input, pearl output. -/
abbrev ReverseConfiguration := Configuration d false P hJ L a g e X x

variable (c : Configuration d out P hJ L a g e X x)

/-- At time zero the original ordinary ray hits the marked value of the
original mixed perturbed solution. -/
theorem Configuration.ray_at_mark :
    ((e (c.ray.curve ⟨0, zero_mem_rayDomain out⟩) : L a) : M) =
      c.filled.solution.toFun (-d.puncture 0) := by
  rw [c.ray.nodeValue]
  exact congrArg Subtype.val (e.apply_symm_apply (attachment d out P hJ (L a) g c.filled.solution))

/-- This is also the exact value of the continuous filled map at the
genuine expanded point. -/
theorem Configuration.ray_at_expanded_mark :
    ((e (c.ray.curve ⟨0, zero_mem_rayDomain out⟩) : L a) : M) =
      c.filled.map ((explicitPolygonExpansion (mixedPSSPolygonData d out P hJ)).embed (attachmentPoint d)) :=
  (Configuration.ray_at_mark d out P hJ L a g e X x c).trans
    (filled_attachment d out P hJ (L a) g c.filled).symm

/-- The genuine cap and ray carry the ordinary integral class of the
projected capped chain. The ordinary ray lies on the brane. -/
def Configuration.relClass (r : SelfChordReferenceCap (L a) g.val g.property.1 g.property.2.1) :
    Floer.DiscClass (L a) := cappedRelativeClass d out P hJ L a g c.filled r

/-- The class readout agrees with the literal cone class on the same
filled map and the same physical chord cap. -/
theorem Configuration.disc_relClass (r : SelfChordReferenceCap (L a) g.val g.property.1 g.property.2.1) :
    PolygonClass.disc (X := TopCat.of M) L a (Configuration.relClass d out P hJ L a g e X x c r) =
      cappedConeClass d out P hJ L a g c.filled r :=
  disc_cappedRelativeClass d out P hJ L a g c.filled r

section Incidence

variable [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ B] [CompactSpace B] [T2Space B]
  (hX : IsAdaptedPseudoGradient f X)

/-- The pinned ray is equivalent to actual incidence of the cap evaluation
with the correct stable or unstable flow set. The filled map is unchanged. -/
def configurationEquivIncidence : Configuration d out P hJ L a g e X x ≃
    {u : FilledSolution d out P hJ (L a) g //
      Tendsto (fun s ↦ hX.flow s (node d out P hJ L a g e u)) (rayFilter out) (𝓝 x.val)} where
  toFun c := ⟨c.filled,
    HalfTrajectory.flow_tendsto hX (rayDomain_preconnected out) c.ray (rayDomain_mem_rayFilter out)⟩
  invFun u := ⟨u.val, HalfTrajectory.ofFlow hX (rayDomain_mem_rayFilter out) u.property⟩
  left_inv := by
    rintro ⟨u, ray⟩
    exact congrArg (Configuration.mk u)
      (HalfTrajectory.eq_of_same_node hX (rayDomain_preconnected out) _ ray)
  right_inv _ := rfl

end Incidence

end JainFirst.PaperFaithful.Pearl.MixedPSS
