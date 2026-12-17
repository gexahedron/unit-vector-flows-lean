module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialShiftDerivative
public import JainFirst.Native.StripChartShiftFamily
public import JainFirst.Native.StripLocalPhaseQuotient
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.NativeInterface.V2.Strips
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! The actual longitudinal derivative at every zero of an open native chart. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7800000
set_option synthInstance.maxHeartbeats 155000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => sphereProductInclusion D
local notation "L" X => V2.decoratedLabels G X
local notation "ds" => ((1, 0) : Point)
local notation "ν" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (A : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  {input output : HamiltonianChord (I := sphereProductModel (Dart E)) A (V2.decoratedLabels G X)
    (V2.decoratedLabels G Y)}
  (u : Strip A input output)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u))) {δ : ℝ}

local notation "u₀" => HeightGraphStripMap.ofStrip G X Y u
local notation "W" => StripW1p δ (roundGraphSpatialPlanes G φ u₀ T) 4

/-- A nearby native zero has in the original weighted completion the true
translation orbit. It is annihilated by the derivative of the section,
and its averaged slice pairing is the derivative of the physical phase. -/
theorem exists_roundGraphSpatialShiftOrbit
    {rate : ℝ} (hδ : 0 ≤ δ) (hRate : δ < rate)
    (hEnds : ∀ (y : Strip A input output) (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ s t, t ∈ Icc (0 : ℝ) 1 → (if out then s ≤ -R else R ≤ s) →
        ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ ι (stripMap y.map z) -
          ι ((if out then output else input).val (chordParameter z.2))) closedStrip (s, t)‖ ≤
          C * Real.exp (-rate * |s|))
    (S : SpatialStripTube Iₛ (M := P) δ (roundGraphSpatialPlanes G φ u₀ T))
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u₀ T)
    (background : Point →ᵇ Jets) (hJet : ∀ z ∈ closedStrip, background z = roundGraphSpatialJetAt G φ u₀ T z)
    {ρ : ℝ} (hρ : 0 < ρ) (U : Set Features) (hU : IsOpen U)
    (hFeat : range (roundGraphSpatialFeatures G φ u₀ T) ⊆ U)
    (Q : Features × Ambient → Fibre) (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ))
    (hRecover : ∀ (p : Square) (y : P), ‖ι y - ι (u.map p)‖ < ρ →
      let x := Q (roundGraphSpatialFeatures G φ u₀ T p, ι y - ι (u.map p))
      x ∈ ball (0 : Fibre) S.radius ∧ roundGraphSpatialCompactTube G φ u₀ T (p, x) = y)
    (N : Set W) (hN : N ⊆ S.region) (sectionMap : W → StripLp (E := Fibre) 4)
    (r : {b : W // b ∈ N ∧ sectionMap b = 0} → {v : Strip A input output // v.Nonstationary})
    (hr : IsOpenEmbedding r) (hMap : ∀ b, (r b).val.map = S.map b.val)
    (hClose : ∀ b : {b : W // b ∈ N ∧ sectionMap b = 0}, ∀ z ∈ closedStrip,
      ‖ι (stripMap (S.map b.val) z) - ι (stripMap u.map z)‖ ≤ ρ / 2)
    (slice : W →L[ℝ] ℝ) (K : Point × Ambient → ℝ)
    (hPhase : ∀ b : {b : W // b ∈ N ∧ sectionMap b = 0},
      stripShiftIntegral K ds (ι ∘ stripMap (r b).val.map) 0 = slice b.val)
    (b : {b : W // b ∈ N ∧ sectionMap b = 0})
    (D₀ : W →L[ℝ] StripLp (E := Fibre) 4) (hD : HasFDerivAt sectionMap D₀ b.val) :
    ∃ orbit : W,
      (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
        stripJet δ (fun z ↦ S.frame b.val z (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap (S.map b.val)) z ds)) ∧
      D₀ orbit = 0 ∧
      HasDerivAt (stripShiftIntegral K ds (ι ∘ stripMap (r b).val.map)) (slice orbit) 0 := by
  obtain ⟨f, hf₀, hf⟩ := exists_eventually_shifted_state_of_openEmbedding A input output N
    sectionMap S.map r hr hMap b
  have hFamily : ∀ᶠ a in 𝓝 (0 : ℝ), f a ∈ S.region ∧ S.map (f a) = compactStripShift a (r b).val.map ∧
      ∀ z ∈ closedStrip, ‖ι (stripMap (r b).val.map (z + (a, 0))) - ι (stripMap u.map z)‖ ≤ ρ / 2 :=
    hf.mono fun a ha ↦ by
      refine ⟨hN ha.1, ha.2.2, fun z hz ↦ ?_⟩
      have h := hClose ⟨f a, ha.1, ha.2.1⟩ z hz
      change ‖ι (stripMap (S.map (f a)) z) - ι (stripMap u.map z)‖ ≤ ρ / 2 at h
      have hShift : z + ((a, 0) : Point) = (z.1 + a, z.2) :=
        Prod.ext rfl (by simp only [Prod.snd_add, add_zero])
      rw [hShift]
      rw [ha.2.2, stripMap_compactStripShift] at h
      exact h
  obtain ⟨orbit, hFD, hRaw⟩ := exists_roundGraphSpatialShiftDerivative G φ A u (r b).val T hδ hRate
    (fun y _ ↦ hEnds y) S hTube background hJet hρ U hU hFeat Q hQ hRecover f hFamily
  have hSec := hD.comp_hasDerivAt_of_eq 0 hFD hf₀.symm
  have hSec0 : HasDerivAt (sectionMap ∘ f) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : StripLp (E := Fibre) 4)).congr_of_eventuallyEq
      (hf.mono fun a ha ↦ ha.2.1)
  refine ⟨orbit, ?_, hSec.unique hSec0, ?_⟩
  · rw [hf₀] at hRaw
    rwa [hMap b] at hRaw
  · apply (slice.hasFDerivAt.comp_hasDerivAt 0 hFD).congr_of_eventuallyEq
    filter_upwards [hf] with a ha
    let x : {x : W // x ∈ N ∧ sectionMap x = 0} := ⟨f a, ha.1, ha.2.1⟩
    have hx : (r x).val.map = compactStripShift a (r b).val.map := (hMap x).trans ha.2.2
    calc
      stripShiftIntegral K ds (ι ∘ stripMap (r b).val.map) a =
          stripShiftIntegral K ds (ι ∘ stripMap (compactStripShift a (r b).val.map)) 0 :=
        stripShiftIntegral_compactStripShift ι K (r b).val.map a
      _ = stripShiftIntegral K ds (ι ∘ stripMap (r x).val.map) 0 := by rw [hx]
      _ = slice (f a) := hPhase x

end JainFirst.Floer.V4

