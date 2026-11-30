module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonEndTraceFrame
public import JainFirst.Floer.HarmonicEndSideLabels
public import JainFirst.Native.StripAnalysis.TransverseModel
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-! Read the original harmonic collar's side indices and exact trace
planes through the chosen graph end frame. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open JainFirst.Floer JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

/-- The lower and upper sides of the original signed harmonic end. -/
@[expose] def harmonicEndSideIndex {n : ℕ} (i : Fin (n+1)) (upper : Bool) : Fin (n+1) :=
  if upper then
    if i = 0 then i else finRotate (n+1) i
  else
    if i = 0 then finRotate (n+1) i else i

variable {V E : Type} [Fintype V] [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (X : Fin (n+1) → Option V2.Label)
  {u : ℂ → Dart E → UnitSphere} (F : GraphPolygonReferenceField d₀.val u)
  (hSide : ∀ j, MapsTo u (d₀.val.side j) (V2.decoratedLabels G (FloerGeometry.sideLabels X j)))
  (P : Option V2.Label → Option V2.Label → StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : (sphereProductForm (Dart E)).Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (V2.decoratedLabels G a) (V2.decoratedLabels G b) → ZMod 2)
  (i : Fin (n+1))

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Mₛ" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "R" => harmonicAffineEndRadii d₀.val hn
local notation "e" => StripLikeEnd.toFun (AffineEndRadii.chart (R) i)
local notation "Pair" => FloerGeometry.stripDataAtEnd (blockFloerGeometry P J hJ degree) X i
local notation "U" => endHalfStrip (decide (i=0))
local notation "Tube" => F.tube G φ (FloerGeometry.sideLabels X)
local notation "lower" => Fin.cases (X 0) (fun j ↦ X (Fin.castSucc j)) i
local notation "upper" => Fin.cases (X (Fin.last n)) (fun j ↦ X (Fin.succ j)) i
local notation "L" a => V2.decoratedLabels G a
local notation "time" b => (if b then (1 : ℝ) else 0)

/-- The chosen harmonic coordinates have the two actual prescribed side
indices, including the orientation of the output collar. -/
theorem harmonicGraphEnd_map_side (b : Bool) {s : ℝ} (hs : (s,time b) ∈ U) :
    (e) (s,time b) ∈ d₀.val.side (harmonicEndSideIndex i b) := by
  have h₀ : (s,0) ∈ U := ⟨hs.1,by norm_num⟩
  rcases n with _ | n
  · omega
  · have h := (harmonicAffineEndRadii d₀.val hn).chart_boundarySides i h₀
    cases b
    · exact h.1
    · exact h.2

include hSide in
/-- The exact same chart frame used for the end symbol takes each genuine
graph trace to its corresponding fixed lower or upper model plane. -/
theorem harmonicGraphEndChartFrame_mem_plane
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ,Fibre) Mₛ Fibre ∞) (c : StripTransverseModel Fibre)
    (hLower : ψ.toOpenPartialHomeomorph.IsImage (L lower) c.lowerPlane)
    (hUpper : ψ.toOpenPartialHomeomorph.IsImage (chordFlow Pair 0 1 ⁻¹' L upper) c.upperPlane)
    (b : Bool) {s : ℝ} (hs : (s,time b) ∈ U)
    (hψ : chordFlowRawEnd Pair (u ∘ (e)) (s,time b) ∈ ψ.source) (v : Fibre) :
    chartFibreFDeriv (polygonEndChartTube Pair ψ (e) (Tube)) (s,time b) 0 v ∈ c.planes b s ↔
      v ∈ F.planes G φ (FloerGeometry.sideLabels X) hSide (harmonicEndSideIndex i b) ((e) (s,time b)) := by
  let q := (s,time b)
  let j := harmonicEndSideIndex i b
  have hw : (e) q ∈ d₀.val.side j := harmonicGraphEnd_map_side hn d₀ i b hs
  have hz : (e) q ∈ d₀.val.surface := ((R).chart i).mapsTo_surface hs
  have hy : chordFlow Pair q.2 0 ((Tube) ((e) q,0)) ∈ ψ.source := by
    rw [F.tube_zero G φ (FloerGeometry.sideLabels X) hz]
    exact hψ
  have hLabels := harmonicEnd_sideLabels ((by decide : 1 ≤ 2).trans hn) X i
  have hImg : ψ.toOpenPartialHomeomorph.IsImage
      (chordFlow Pair 0 q.2 ⁻¹' (L (FloerGeometry.sideLabels X j))) (c.planes b s) := by
    cases b
    · change ψ.toOpenPartialHomeomorph.IsImage
        (chordFlow Pair 0 0 ⁻¹' L (FloerGeometry.sideLabels X (if i=0 then finRotate (n+1) i else i))) c.lowerPlane
      have hid : chordFlow Pair 0 0 = (id : Mₛ → Mₛ) := funext fun a ↦ chordFlow_self Pair 0 a
      rw [hid,preimage_id,hLabels.1]
      exact hLower
    · change ψ.toOpenPartialHomeomorph.IsImage
        (chordFlow Pair 0 1 ⁻¹' L (FloerGeometry.sideLabels X (if i=0 then i else finRotate (n+1) i))) c.upperPlane
      rw [hLabels.2]
      exact hUpper
  obtain ⟨r,_,hr,_,_,f,hf,_⟩ := F.exists_tube_radius G φ (FloerGeometry.sideLabels X)
  have h₀ : (0 : Fibre) ∈ ball 0 r := mem_ball_self hr
  exact graphPolygonEndChartFrame_mem_plane G φ (FloerGeometry.sideLabels X) F hSide Pair
    ψ (e) q j hw (c.planes b s) hImg hy hr (f ((e) q) 0 h₀) (hf ((e) q) 0 h₀) v

end JainFirst.Floer.V4
