module

public import JainFirst.Unconditional.RelativeParameterRegularity.Local
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityGlobal

/-!
# Residual regularity on the full native carrier

Take a countable subcover only on the positive part of the neck line.
At zero, surjectivity of the state block already suffices for every
relative parameter. There is no energy or neck cutoff.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.RelativeHomotopyChartCover

open Floer Analysis JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- Adding the neck direction at the identity face preserves surjectivity. -/
theorem geometric_onto_of_state
    {X P Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X × (ℝ × P) → Y} {x : X} {t : ℝ} {a : P}
    (hd : DifferentiableAt ℝ F (x,(t,a)))
    (hs : Surjective (fderiv ℝ (fun y ↦ F (y,(t,a))) x)) :
    Surjective (fderiv ℝ (fun z : X × ℝ ↦ F (z.1,(z.2,a))) (x,t)) := by
  let g : X × ℝ → Y := fun z ↦ F (z.1,(z.2,a))
  have hg : DifferentiableAt ℝ g (x,t) := hd.comp (x,t)
    (differentiableAt_fst.prodMk (differentiableAt_snd.prodMk (differentiableAt_const _)))
  have he : fderiv ℝ (fun y ↦ F (y,(t,a))) x =
      (fderiv ℝ g (x,t)).comp (ContinuousLinearMap.inl ℝ X ℝ) :=
    JainFirst.fderiv_fixedParameter hg
  rw [he] at hs
  exact fun y ↦ let ⟨v,hv⟩ := hs y; ⟨(v,0),hv⟩

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {P : Type} [TopologicalSpace P] [BaireSpace P]
  (family : (ℝ × P) → ContinuationData form)
  (lower upper : (ℝ × P) → ChordInterval → Set M)
  (input output : C(ChordInterval, M))

local notation "Z" => NativeCarrier family lower upper input output
local notation "point" => nativePoint family lower upper input output

/-- Pull the local conclusion to a residual set of the very same
parameters, using second countability of the full map space. -/
theorem residual_native_relative [SecondCountableTopology P] [SecondCountableTopology M]
    (Regular : Z → Prop)
    (hLocal : ∀ p (u : ContinuationStrip (family p) (lower p) (upper p) input output),
      0 < p.1 → ∃ U ∈ 𝓝 (point p u), ∃ B : Set P, IsClosed B ∧ IsNowhereDense B ∧
        ∀ z ∈ U, z.val.1.2 ∉ B → Regular z)
    (hFace : ∀ p (u : ContinuationStrip (family p) (lower p) (upper p) input output),
      p.1 = 0 → Regular (point p u)) :
    ∀ᶠ c in residual P, ∀ t : ℝ, 0 ≤ t →
      ∀ u : ContinuationStrip (family (t,c)) (lower (t,c)) (upper (t,c)) input output,
        Regular (point (t,c) u) := by
  let X := NativePositiveSolutions family lower upper input output
  have : SecondCountableTopology X :=
    positiveNativeCarrier_secondCountable family lower upper input output
  have hCover (z : X) : ∃ U ∈ 𝓝 z, ∃ B : Set P, IsClosed B ∧ IsNowhereDense B ∧
      ∀ y ∈ U, y.val.val.1.2 ∉ B → Regular y.val := by
    obtain ⟨u,hu⟩ := z.val.property
    obtain ⟨U,hU,B,hB,hThin,hTest⟩ := hLocal z.val.val.1 u z.property
    have he : point z.val.val.1 u = z.val := Subtype.ext (Prod.ext rfl hu)
    rw [he] at hU
    exact ⟨Subtype.val ⁻¹' U,continuous_subtype_val.continuousAt hU,
      B,hB,hThin,fun y hy ↦ hTest y.val hy⟩
  obtain ⟨G,hd,hg,ht⟩ := exists_cobordismFixedBoundary_denseRegularParameters_of_localCover
    (fun z : X ↦ z.val.val.1.2) (fun z ↦ Regular z.val) hCover
  filter_upwards [residual_of_dense_Gδ hg hd] with c hc
  intro t ht' u
  rcases ht'.eq_or_lt with he|hp
  · exact hFace (t,c) u he.symm
  · exact ht ⟨point (t,c) u,hp⟩ hc

end JainFirst.Unconditional.RelativeHomotopyChartCover
