module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativePreglueTails
public import JainFirst.Floer.V4.PairExistence.StripProductTransportTailC1
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap

/-! A common stationary chord chart controls the actual certified
rotation features of both components at its opposite compact ends. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4900000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "L" X => V2.decoratedLabels G X
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "A₀" => roundGraphHeightPairData G φ
local notation "Width" => Icc (0 : ℝ) 1

variable (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) (sphereProductForm D))
  (hH : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (A₀ X Y).hamiltonian)
  (X Y : Option V2.Label)
  {input middle output : HamiltonianChord (pair X Y) (L X) (L Y)}
  (u : Strip (pair X Y) middle output) (v : Strip (pair X Y) input middle)

local notation "u₀" => HeightGraphStripMap.ofStrip G X Y u
local notation "v₀" => HeightGraphStripMap.ofStrip G X Y v
local notation "w₀" => heightGraphStripStraightenedMap G X Y φ u₀
local notation "w₁" => heightGraphStripStraightenedMap G X Y φ v₀

include hH in
/-- The end constancy used to align both nonlinear tube charts follows
from the certified component transports at the fixed common chord. -/
theorem roundGraphRelative_commonChord_rotation_end
    (hRound : RoundGraphChordGraphNeighborhoods G pair)
    (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)))
    (U : StripProductTransport (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y v)))
    (hT : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate w₀ d) (T.coords d).matrix)
    (hU : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate w₁ d) (U.coords d).matrix)
    (ψ : PartialDiffeomorph (sphereProductModel (Dart E)) 𝓘(ℝ,Dart E → EuclideanSpace ℝ (Fin 2))
      (Dart E → UnitSphere) (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)
    (hx : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0) :
    (∀ t, T.matrixMap (chordFinish,t) = T.matrixMap (chordFinish,stripTransportMidpoint)) ∧
    (∀ t, U.matrixMap (chordStart,t) = U.matrixMap (chordStart,stripTransportMidpoint)) := by
  have hMaps {i o : HamiltonianChord (pair X Y) (L X) (L Y)} (w : Strip (pair X Y) i o) :
      heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y w) =
        chordFlowStraightenedMap (hσ).isNondegenerate w := by
    ext q
    change chordFlow (A₀ X Y) (q.2 : ℝ) 0 (w.map q) =
      chordFlow (pair X Y) (q.2 : ℝ) 0 (w.map q)
    unfold chordFlow chordVectorField
    rw [hH X Y]
  have hL (t : ChordInterval) : w₀ (chordFinish,t) = middle.val chordStart := by
    rw [hMaps u]
    exact chordFlowStraightenedMap_atInput (hσ).isNondegenerate u t
  have hR (t : ChordInterval) : w₁ (chordStart,t) = middle.val chordStart := by
    rw [hMaps v]
    exact chordFlowStraightenedMap_atOutput (hσ).isNondegenerate v t
  obtain ⟨κ,hκ,C,hC,hu,hv⟩ := exists_roundGraphRelativePreglue_commonTailC1 G φ pair hH hRound X Y u v ψ hx hzero
  let ρ₀ (s : ℝ) := Real.exp (-(κ*s))
  let ρ₁ (s : ℝ) := Real.exp (κ*s)
  have hρ₀ : Tendsto ρ₀ atTop (𝓝 0) := by
    let h := tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ)
    simpa only [ρ₀,Function.comp_apply,neg_mul] using Real.tendsto_exp_atBot.comp h
  have hρ₁ : Tendsto ρ₁ atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot_of_pos hκ)
  have hc₀ := T.exists_certified_end_C1_of_chart hT
    (heightGraphStripStraightenedMap_smooth G X Y φ u₀) true hL ψ hx hzero hρ₀
    (Eventually.of_forall fun s ↦ Real.exp_nonneg (-(κ*s))) hC (by simpa only [hMaps u] using hu)
  have hc₁ := U.exists_certified_end_C1_of_chart hU
    (heightGraphStripStraightenedMap_smooth G X Y φ v₀) false hR ψ hx hzero hρ₁
    (Eventually.of_forall fun s ↦ Real.exp_nonneg (κ*s)) hC (by simpa only [hMaps v] using hv)
  exact ⟨hc₀.1,hc₁.1⟩


end JainFirst.Floer.V4
