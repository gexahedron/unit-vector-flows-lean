module

import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import JainFirst.Pairwise.TrineSpatialZeroRepresentation
public import JainFirst.Pairwise.TrineSpatialNativeZeroTopology
public import JainFirst.Floer.V4.PairExistence.SpatialStripRepresentationTopology
import all JainFirst.Floer.Strip

/-! The genuine trine section zeros embed in the original native strip topology. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2800000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => TrineSpatialJetFeatures

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
  {δ : ℝ} (S : SpatialStripTube I₃ (M := TrineProduct) δ
    (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))

local notation "planes" => trineSpatialPlanes u.map T (trineSpatialStripEdges u)
local notation "G" => trineSpatialResidualPrincipal u.map D
local notation "F" => trineSpatialResidualZeroth u.map D

/-- The actual completed zeros and the literal native map topology agree near
any nonstationary trine strip with Fredholm linearization. -/
theorem exists_trineSpatialSectionZero_nonstationary_embedding
    (hu : u.Nonstationary)
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (hmap : S.map 0 = u.map)
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (a : Bool → TrineProduct)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out)
    (hδ : 0 < δ) (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ Floer.closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ Metric.ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ Metric.ball (0 : Fibre) S.radius))
    (hbackground : background ∈ boundedCompositionDomain U)
    (hFredholm : (S.spatialLinearization background U hU G F hG hF).IsFredholm) :
    let W := StripW1p δ planes 4
    let sectionMap := S.spatialSection background U hU G F hG hF
    ∃ N : Set W, IsOpen N ∧ (0 : W) ∈ N ∧ N ⊆ S.region ∧
      ∃ r : {b : W // b ∈ N ∧ sectionMap b = 0} →
          {w : Strip D input output // w.Nonstationary},
        IsEmbedding r ∧ (∀ b, (r b).val.map = S.map b.val) ∧
          ∃ b, b.val = 0 ∧ (r b).val = u := by
  let W := StripW1p δ planes 4
  let J := G
  let rhs := F
  let sec := S.spatialSection background U hU J rhs hG hF
  obtain ⟨N₁, hN₁, h0₁, hSub₁, r₁, hCont₁, _, hMap₁, b₀, hb₀, hb₀u⟩ :=
    exists_trineSpatialSectionZero_nonstationary_representation u T S hu hTube hmap hCert hγ hDecay a ha
      hδ background hJet U hU hG hF hbackground
  obtain ⟨N₂, hN₂, h0₂, _, hEmb₂⟩ := exists_trineSpatialTube_isEmbedding_sectionMaps
    u.map T (trineSpatialStripEdges u) S background U hU J rhs hG hF hδ.le hTube hmap hbackground hFredholm
  let N := N₁ ∩ N₂
  let Z : Set W := {b | b ∈ N ∧ sec b = 0}
  let Z₁ : Set W := {b | b ∈ N₁ ∧ sec b = 0}
  let Z₂ : Set W := {b | b ∈ N₂ ∧ sec b = 0}
  have h₁ : Z ⊆ Z₁ := fun _ h ↦ ⟨h.1.1, h.2⟩
  have h₂ : Z ⊆ Z₂ := fun _ h ↦ ⟨h.1.2, h.2⟩
  let R := r₁ ∘ Set.inclusion h₁
  let eval (w : {w : Strip D input output // w.Nonstationary}) := w.val.map
  have hEval : Continuous eval := by
    exact (continuous_induced_dom :
      Continuous (fun w : Strip D input output ↦ w.map)).comp continuous_subtype_val
  have hMap (b : Z) : eval (R b) = S.map b.val := hMap₁ (Set.inclusion h₁ b)
  have hComp : IsEmbedding (eval ∘ R) := by
    rw [show eval ∘ R = fun b : Z ↦ S.map b.val from funext hMap]
    exact hEmb₂.comp (IsEmbedding.inclusion h₂)
  have hCont : Continuous R := hCont₁.comp (IsEmbedding.inclusion h₁).continuous
  refine ⟨N, hN₁.inter hN₂, ⟨h0₁, h0₂⟩, fun _ h ↦ hSub₁ h.1, R,
    IsEmbedding.of_comp hCont hEval hComp, hMap, ?_⟩
  let b : Z := ⟨0, ⟨h0₁, h0₂⟩, hb₀ ▸ b₀.property.2⟩
  have hb : Set.inclusion h₁ b = b₀ := Subtype.ext hb₀.symm
  exact ⟨b, rfl, by simpa only [R, Function.comp_apply, hb] using hb₀u⟩

end JainFirst.Pairwise.TrineAmbient
