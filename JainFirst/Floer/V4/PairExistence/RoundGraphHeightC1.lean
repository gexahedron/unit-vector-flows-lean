module

public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
public import JainFirst.Floer.V4.PairExistence.HeightFlowRotations
public import JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.PairExistence.RoundGraphNativePairs
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Native.SliceBlockGeometry

/-!
# Uniform quantitative C¹ decay for the selected graph height chords

The finite common rate is computed from the two actual transverse ends of every
chord in the chosen family. At each end it covers every strip incident there.
-/

public noncomputable section

open Filter Manifold Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace JainFirst.Floer.V4

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "F" => sphereProductForm (Dart E)
local notation "J₀" => potentialProductStructure (Dart E)
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "D" => roundGraphHeightPairData G φ
local notation "L" X => V2.decoratedLabels G X
local notation "j" X => decoratedBraneParam G φ (V2.decoration X)
local notation "C" => (fun X Y : Option V2.Label ↦ HamiltonianChord (D X Y) (L X) (L Y))
local notation "n" X => Module.finrank ℝ (V5.braneModelSpace V E (V2.decoration X))
local notation "W" X => BoundaryCoordinates (n X)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

/-- The selected height family untwists to a fixed round complex structure. -/
theorem roundGraphHeightPairData_pulledStructure (X Y : Option V2.Label)
    (t : ℝ) (x : Mₛ) (w : TangentSpace Iₛ x) :
    chordFlowPulledStructure (D X Y) (hσ).isNondegenerate x t w = (J₀).toEndomorphism x w :=
  chordFlowPulledStructure_eq_round_of_height (D X Y) (roundGraphHeightAxes G φ X Y)
    (roundGraphHeightPairData_vectorField G φ X Y)
    (roundGraphHeightPairData_complexStructure G φ X Y) t x w

/-- At each actual chord, the end chart and the open interval of C¹ rates work
for every strip incident at that end. -/
theorem exists_roundGraphHeightPairData_commonEndC1 (X Y : Option V2.Label)
    (g : C X Y) (out : Bool) :
    ∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W X) Mₛ (W X) ∞,
      g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
      ∃ γ > 0, ∀ (other : C X Y)
          (u : Strip (D X Y) (if out then other else g) (if out then g else other))
          (rate : ℝ), 0 < rate → rate < γ →
        ∃ B > 0, ∀ᶠ s : ℝ in (if out then atBot else atTop), ∀ t ∈ T,
          (v u) (s, t) ∈ ψ.source ∧ ‖ψ ((v u) (s, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  let P := D X Y
  let A := V2.decoration X
  let B := V2.decoration Y
  let hnd := (decorated_nativeNondegenerate_iff G φ P A B).1
    (roundGraphHeightPairData_nativeNondegenerate G φ X Y)
  have hA : range (j X) = L X := range_decoratedBraneParam G φ A
  have hB : range (j Y) = L Y := range_decoratedBraneParam G φ B
  have hdim : (n X) = (n Y) := by
    have hx := decoratedBraneParam_half_dimension G φ A
    have hy := decoratedBraneParam_half_dimension G φ B
    change 2 * (n X) = _ at hx
    change 2 * (n Y) = _ at hy
    omega
  let hJ := roundGraphHeightPairData_pulledStructure G φ X Y
  let hcomp := Native.Slice.Block.productStructure_compatible (Dart E)
  cases out
  · have hc := exists_chordFlow_commonInputC1 P hσ hcomp hJ hnd
    rw [hA, hB] at hc
    obtain ⟨ψ, hx, hzero, γ, hγ, hbound⟩ := hc g
    refine ⟨ψ, hx, hzero, γ, hγ, fun other u rate hr hrg ↦ ?_⟩
    obtain ⟨B, hB, hb⟩ := hbound other u rate hr hrg
    refine ⟨B, hB, ?_⟩
    filter_upwards [hb, eventually_ge_atTop (0 : ℝ)] with s hs hnon s' ht
    simpa only [abs_of_nonneg hnon] using hs s' ht
  · have hc := exists_chordFlow_commonOutputC1 P hσ hcomp hJ hnd
    rw [← hdim, hA, hB] at hc
    obtain ⟨ψ, hx, hzero, γ, hγ, hbound⟩ := hc g
    refine ⟨ψ, hx, hzero, γ, hγ, fun other u rate hr hrg ↦ ?_⟩
    obtain ⟨B, hB, hb⟩ := hbound other u rate hr hrg
    refine ⟨B, hB, ?_⟩
    filter_upwards [hb, eventually_le_atBot (0 : ℝ)] with s hs hnon s' ht
    simpa only [abs_of_nonpos hnon, neg_mul_neg] using hs s' ht

/-- One common open C¹ rate interval applies to every end on the selected finite
actual chord bases. -/
theorem exists_roundGraphHeightPairData_uniform_C1 :
    ∃ γ > (0 : ℝ), ∀ (X Y : Option V2.Label) (g : C X Y) (out : Bool),
      ∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W X) Mₛ (W X) ∞,
        g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
        ∀ (other : C X Y)
          (u : Strip (D X Y) (if out then other else g) (if out then g else other))
          (rate : ℝ), 0 < rate → rate < γ →
        ∃ B > 0, ∀ᶠ s : ℝ in (if out then atBot else atTop), ∀ t ∈ T,
          (v u) (s, t) ∈ ψ.source ∧ ‖ψ ((v u) (s, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  classical
  choose ψ hsource hzero γ hγ hc1 using exists_roundGraphHeightPairData_commonEndC1 G φ
  let : ∀ X Y : Option V2.Label, Fintype (C X Y) := roundGraphHeightPairGenerators G φ
  let Q := Σ X : Option V2.Label, Σ Y : Option V2.Label, (C X Y) × Bool
  let : Fintype Q := inferInstance
  let α : Q → ℝ := fun q ↦ γ q.1 q.2.1 q.2.2.1 q.2.2.2
  by_cases h : (Finset.univ : Finset Q).Nonempty
  · refine ⟨Finset.univ.inf' h α, (Finset.lt_inf'_iff h).2
      (fun q _ ↦ hγ q.1 q.2.1 q.2.2.1 q.2.2.2), ?_⟩
    intro X Y g out
    refine ⟨ψ X Y g out, hsource X Y g out, hzero X Y g out, fun other u rate hr hrate ↦ ?_⟩
    exact hc1 X Y g out other u rate hr (hrate.trans_le
      (Finset.inf'_le α (Finset.mem_univ (⟨X, Y, g, out⟩ : Q))))
  · refine ⟨1, one_pos, fun X Y g out ↦ (h ⟨⟨X, Y, g, out⟩, Finset.mem_univ _⟩).elim⟩

end JainFirst.Floer.V4
