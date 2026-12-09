module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonSeedLongitudinalLp
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonTransportedNative
public import JainFirst.NativeInterface.V2.BlockPolygonSourceDifferential
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.Native.SliceBlockGeometry

/-! A genuinely completed local zero gives the original native polygon for
the moving domain and Hamiltonian parameter, with its literal prescribed chord maps. -/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Λ V E : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (pair : Option V2.Label → Option V2.Label →
    StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  (hH : ∀ X Y, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
  (hRound : RoundGraphChordGraphNeighborhoods G pair)
  (degree : ∀ X Y, HamiltonianChord (pair X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y) → ZMod 2)
  (κ : ℕ → Λ → ℂ → (Dart E → UnitSphere) → ℂ →L[ℝ] ℝ)
  (hκ : ∀ r v, ContMDiff
    (𝓘(ℝ, Λ).prod (𝓘(ℝ, ℂ).prod (sphereProductModel (Dart E)))) 𝓘(ℝ) ∞
    (fun p : Λ × ℂ × (Dart E → UnitSphere) ↦ κ r p.1 p.2.1 p.2.2 v))
  (a : Λ) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Option V2.Label) (d₀ : NormalizedDomain n)

variable (x : ∀ i : Fin n,
    (blockSeedParameterGeometry κ hκ
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).Generators
      (X i.castSucc) (X i.succ))
  (z : (blockSeedParameterGeometry κ hκ
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).Generators
      (X 0) (X (Fin.last n)))
  (u : Polygon
    ((blockSeedParameterGeometry κ hκ
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).polygonData n X (Subtype.val d₀))
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
    ((blockSeedParameterGeometry κ hκ
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).endPaths X x z))


variable (A : GraphPolygonReferenceField d₀.val u.toFun) (δ : ℝ)

local notation "D" => Dart E
local notation "J₀" => potentialProductStructure D
local notation "hJ" => Native.Slice.Block.productStructure_compatible D
local notation "B" => (Fin (n-2) → ℝ)
local notation "L" => V2.decoratedLabels G
local notation "Base" => blockFloerGeometry pair (J₀) (hJ) degree
local notation "Selected" a:max => blockSeedParameterGeometry κ hκ (Base) a
local notation "Q" => FloerGeometry.polygonData (Selected a) n X (Subtype.val d₀)
local notation "labels" => FloerGeometry.sideLabels X
local notation "ends" => FloerGeometry.endPaths (Selected a) X x z
local notation "Feature" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "S" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Src" => harmonicNormalizedSource hn d₀
local notation "Planes" => GraphPolygonReferenceField.planes G φ (labels) A u.onSide

include hH hRound x z in
/-- The weighted displacement produces a native polygon in the very same
selected family, at any neighbouring marked domain and seed parameter.
Finite energy and the actual prescribed chord limits are derived. -/
theorem exists_graphPolygonSeed_nativeMap
    (hδ : 0 < δ) (background : d₀.val.surface →ᵇ (Feature × (Feature × Feature)))
    (hBackground : ∀ w : d₀.val.surface, background w = polygonFeatureFirstJet d₀.val (S) A.features w.val)
    (T : PolygonValueTube (I := sphereProductModel D) (M := D → UnitSphere) d₀.val (S) (Planes) 4)
    (hTube : T.tube = A.tube G φ (labels))
    (b : PolygonW1p (S) d₀.val (Planes) 4) (hb : ContDiffOn ℝ ∞ (T.valueAt b) d₀.val.surface)
    {p : B} (hp : p ∈ (Src).transportParameters) (param : Λ) :
    let d := (Src).domain p
    let σ := (Src).discTransportInverse p
    let Q' := ((Selected param).polygonData n X d)
    PerturbedCR Q' (T.map b ∘ σ) →
      ∃ w : Polygon Q' ((L) ∘ (labels)) (ends), w.toFun = T.map b ∘ σ := by
  dsimp only
  intro hEq
  let d := (Src).domain p
  let σ := (Src).discTransportInverse p
  let Q' := ((Selected param).polygonData n X d)
  obtain ⟨hS,hC⟩ := blockSeedParameterGeometry_harmonicSobolev pair (J₀) (hJ) degree
    κ hκ a X d₀.val hn δ
  have hEndGeometry := blockSeedParameterGeometry_matchesEnds pair (J₀) (hJ) degree κ hκ param
  have hσ := harmonicNormalizedSource_inverse_contDiffOn hn d₀ hp
  have hMaps : MapsTo σ d.surface d₀.val.surface := (Src).discTransportInverse_mapsTo hp
  have hSide (i : Fin (n+1)) : MapsTo σ (d.side i) (d₀.val.side i) :=
    (Src).discTransportInverse_mapsTo_side hp i
  have hEnd (i : Fin (n+1)) :
      EqOn (σ ∘ (Q'.endChart i).toFun) ((Q).endChart i).toFun (endHalfStrip (decide (i = 0))) := by
    intro q hq
    change σ ((Q'.endChart i).toFun q) = ((Q).endChart i).toFun q
    simpa only [Q',blockSeedParameterGeometry,blockSeedFamilyFloerGeometry_chart] using
      (blockFloerGeometry_harmonicSourceTransport_inverseEnd pair (J₀) (hJ) degree X hn d₀ hp i hq)
  have hRef := memLp_graphPolygonSeed_end_longitudinal G φ pair hH hRound degree κ hκ a hn X d₀.val x z u
  exact exists_graphPolygonTransported_native_of_reference G φ (labels) (Selected param) X (Q)
    u A hEndGeometry hS hδ hC background hBackground T hTube b hb hσ hMaps hSide hEnd hRef hEq

end JainFirst.Floer.V4
