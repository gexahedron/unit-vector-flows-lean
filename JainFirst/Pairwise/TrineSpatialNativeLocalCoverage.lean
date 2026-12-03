module

public import JainFirst.Pairwise.TrineSpatialNativeRecovery
public import JainFirst.Pairwise.TrineHeightDecay

/-! One family-uniform weight interval for native trine map coverage. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Jets" => TrineSpatialJetFeatures
local notation "Point" => (ℝ × ℝ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Before choosing the compatible datum or either end, fix a weight
interval on which every actual trine tube covers a native map neighborhood.
The state and its original boundary trace are conclusions. -/
theorem exists_trineHeight_family_uniform_spatialLocalCoverage
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ γ > (0 : ℝ), ∀ (D : StripData trineProductForm),
      (∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x) →
      (∀ k : Bool × Bool,
        ∃ U : Set P, IsOpen U ∧ globalArcEndPoint k.1 k.2 ∈ U ∧
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, ∀ v : TangentSpace Iₛ p,
            D.complexStructure.tangentEndomorphism (t, p) v = triangleProductStructure p v) →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output)
        (T : StripProductTransport (trineSpatialIndexedMap u.map)) (δ : ℝ),
        0 < δ → δ < γ →
        let planes := trineSpatialPlanes u.map T (trineSpatialStripEdges u)
        ∀ (S : SpatialStripTube Iₛ (M := P) δ planes),
          S.compactTube = trineSpatialCompactTube u.map T →
        ∀ (background : Point →ᵇ Jets),
          (∀ z ∈ Floer.closedStrip, background z = trineSpatialResidualJetAt u.map T z) →
          ∃ η > (0 : ℝ), ∀ w : Strip D input output, dist w.map u.map < η →
            ∃ b : StripW1p δ planes 4, b ∈ S.region ∧ S.map b = w.map := by
  obtain ⟨γ, hγ, hEnds⟩ :=
    exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  refine ⟨γ, hγ, fun D hH hRound input output u T δ hδ hδγ ↦ ?_⟩
  dsimp only
  intro S hTube background hJet
  let rate := (δ + γ) / 2
  have hδr : δ < rate := by dsimp [rate]; linarith
  have hrγ : rate < γ := by dsimp [rate]; linarith
  have hr : 0 < rate := hδ.trans hδr
  obtain ⟨o₀, i₀, hx⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ input
  obtain ⟨o₁, i₁, hy⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ output
  let a (out : Bool) := if out then globalArcEndPoint o₁ i₁ else globalArcEndPoint o₀ i₀
  have ha (out : Bool) (t : ChordInterval) : (if out then output else input).val t = a out := by
    cases out
    · exact hx t
    · exact hy t
  exact exists_trineSpatialTube_native_map_ball u T hδr S hTube background hJet
    (fun w ↦ exists_trineSpatialAmbientChordJets_of_decay w hr
      (hEnds D hH hRound input output w rate hr hrγ) a ha)

end JainFirst.Pairwise.TrineAmbient
