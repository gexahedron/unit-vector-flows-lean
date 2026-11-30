module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeChordStratum
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import all JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Floer.Strip

/-! A simultaneous residual set for the finite actual graph chord strata. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
set_option synthInstance.maxHeartbeats 170000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "F" => sphereProductForm D
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "Point" => (ℝ × ℝ)
local notation "i" => sphereProductInclusion D
local notation "Ref" => roundGraphHeightPairData G φ
local notation "L" Z => V2.decoratedLabels G Z
local notation "B" Z => NativeInterface.V2.graphBranes G φ (V2.decoration Z)
local notation "Λ" => HilbertParameters
local notation "Label" => Option V2.Label
local notation "C" A:max X:max Y:max => HamiltonianChord (I := Iₛ) (A X Y) (L X) (L Y)

private theorem contDiffOn_roundGraphHeight_chordAmbient {X Y : Label} (g : C Ref X Y) :
    ContDiffOn ℝ ∞ (fun w : Point ↦ i (g.val (chordParameter w.2))) closedStrip := by
  let f (w : Point) := chordFlow (Ref X Y) 0 w.2 (g.val chordStart)
  have ht : ContMDiff 𝓘(ℝ, Point) 𝓘(ℝ) ∞ (Prod.snd : Point → ℝ) :=
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Point → ℝ)).contMDiff
  have hf : ContMDiff 𝓘(ℝ, Point) Iₛ ∞ f :=
    (chordFlow_contMDiff (Ref X Y) hσ).comp
      (((contMDiff_const (c := (0 : ℝ))).prodMk ht).prodMk (contMDiff_const (c := g.val chordStart)))
  refine (((sphereProductInclusion_contMDiff D).comp hf).contDiff).contDiffOn.congr ?_
  intro w hw
  change i (g.val (chordParameter w.2)) = i (f w)
  congr 1
  rw [← chord_eq_flow (Ref X Y) hσ g (chordParameter w.2)]
  change chordFlow (Ref X Y) 0 (chordParameter w.2 : ℝ) (g.val chordStart) =
    chordFlow (Ref X Y) 0 w.2 (g.val chordStart)
  rw [show (chordParameter w.2 : ℝ) = w.2 from
    congrArg Subtype.val (projIcc_of_mem zero_le_one hw)]

/-- A residual choice works simultaneously on every ordered graph pair and
every actual chord stratum, with the same weight and chart certificate. -/
theorem residual_roundGraphRelative_regularPairs
    (collars : Label → Label → Set Mₛ)
    (family : ∀ X Y, RoundGraphRelativeHilbertPair G φ X Y (collars X Y))
    {δ rate : ℝ} (hδ : 0 < δ) (hRate : δ < rate)
    (hDecay : ∀ a : Λ,
      let pair := fun X Y ↦ (family X Y).data a
      ∀ X Y (input output : C pair X Y) (u : Strip (pair X Y) input output)
        (out : Bool) (k : ℕ),
        ∃ N R : ℝ, 0 ≤ N ∧ 0 ≤ R ∧ ∀ s t, t ∈ Icc (0 : ℝ) 1 →
          (if out then s ≤ -R else R ≤ s) →
          ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ i (stripMap u.map z) -
            i ((if out then output else input).val (chordParameter z.2))) closedStrip (s,t)‖ ≤
            N * Real.exp (-rate * |s|))
    (hCenters : ∀ a : Λ,
      let pair := fun X Y ↦ (family X Y).data a
      ∀ X Y (input output : C pair X Y) (u : Strip (pair X Y) input output), u.Nonstationary →
      Nonempty (RoundGraphRelativeJointCenter G φ (family X Y) a u δ)) :
    ∀ᶠ a in residual Λ, let pair := fun X Y ↦ (family X Y).data a
      ∀ X Y (input output : C pair X Y) (u : Strip (pair X Y) input output), u.Nonstationary →
      Nonempty (RoundGraphRelativeStripRegular G φ (family X Y) a u δ) := by
  classical
  let _ : ∀ (X Y : Label), Fintype (C Ref X Y) := roundGraphHeightPairGenerators G φ
  let pair (a : Λ) (X Y : Label) := (family X Y).data a
  let Q (a : Λ) := ∀ (X Y : Label) (i₀ o₀ : C Ref X Y),
    let A := family X Y
    let chord := roundGraphRelativeHilbertPair_chordEquiv G φ A a
    ∀ (u : Strip (pair a X Y) (chord i₀) (chord o₀)), u.Nonstationary →
      Nonempty (RoundGraphRelativeStripRegular G φ A a u δ)
  have hGeneric : ∀ᶠ a in residual Λ, Q a := by
    change ∀ᶠ a in residual Λ, ∀ (X Y : Label) (i₀ o₀ : C Ref X Y), _
    rw [eventually_countable_forall]
    intro X
    rw [eventually_countable_forall]
    intro Y
    rw [eventually_countable_forall]
    intro i₀
    rw [eventually_countable_forall]
    intro o₀
    let A := family X Y
    let ends (out : Bool) (w : Point) := i ((if out then o₀ else i₀).val (chordParameter w.2))
    apply residual_roundGraphRelative_regularChordStratum G φ A i₀ o₀ δ hδ hRate ends
    · intro out
      exact contDiffOn_roundGraphHeight_chordAmbient G φ (if out then o₀ else i₀)
    · intro a u out k
      let chord := roundGraphRelativeHilbertPair_chordEquiv G φ A a
      obtain ⟨C₀, R₀, hC₀, hR₀, hDecay⟩ :=
        hDecay a X Y (chord i₀) (chord o₀) u out k
      refine ⟨C₀, R₀, hC₀, hR₀, fun w hw hR ↦ ?_⟩
      have hSame :
          (if out then chord o₀ else chord i₀).val = (if out then o₀ else i₀).val := by
        cases out <;> exact roundGraphRelativeHilbertPair_chordEquiv_val G φ A a _
      have hb := hDecay w.1 w.2 hw hR
      rw [hSame] at hb
      exact hb
    · intro a u hu
      let chord := roundGraphRelativeHilbertPair_chordEquiv G φ A a
      exact hCenters a X Y (chord i₀) (chord o₀) u hu
  filter_upwards [hGeneric] with a ha
  dsimp only
  intro X Y input output u hu
  let e := roundGraphRelativeHilbertPair_chordEquiv G φ (family X Y) a
  obtain ⟨i₀, rfl⟩ := e.surjective input
  obtain ⟨o₀, rfl⟩ := e.surjective output
  exact ha X Y i₀ o₀ u hu

end JainFirst.Floer.V4
