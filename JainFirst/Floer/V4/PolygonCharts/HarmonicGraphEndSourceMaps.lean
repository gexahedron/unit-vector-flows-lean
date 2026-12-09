module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonEndFrameBounds
public import JainFirst.Floer.V4.PolygonCharts.HarmonicGraphEndTraceFrame
public import JainFirst.Native.StripAnalysis.StripTailFrameCutoff
public import JainFirst.NativeInterface.PolygonEndSobolevRestriction
public import JainFirst.NativeInterface.PolygonEndSobolevInsertion
public import JainFirst.NativeInterface.V2.BlockPolygonSobolev
import all JainFirst.NativeInterface.PolygonEndSobolevRestriction
import all JainFirst.NativeInterface.PolygonEndSobolevInsertion

/-! The actual selected harmonic end gives both bounded maps between the
original polygon completion and the constant-trace model strip. -/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open JainFirst.Floer JainFirst.Analysis JainFirst.NativeInterface JainFirst.NativeInterface.V2
open JainFirst.NativeInterface.PolygonEndLocalization
open JainFirst.Native.StripAnalysis JainFirst.NativeInterface.V2.MarkedAffineSplice
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {V E : Type} [Fintype V] [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (X : Fin (n+1) → Option V2.Label)
  {u : ℂ → Dart E → UnitSphere} (F : GraphPolygonReferenceField d₀.val u)
  (hSide : ∀ j, MapsTo u (d₀.val.side j) (V2.decoratedLabels G (FloerGeometry.sideLabels X j)))
  (P : Option V2.Label → Option V2.Label → StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : (sphereProductForm (Dart E)).Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (V2.decoratedLabels G a) (V2.decoratedLabels G b) → ZMod 2)
  (δ : ℝ) (i : Fin (n+1))

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Mₛ" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "Point" => (ℝ × ℝ)
local notation "R" => harmonicAffineEndRadii d₀.val hn
local notation "e" => StripLikeEnd.toFun (AffineEndRadii.chart (R) i)
local notation "K" => FloerGeometry.polygonData (blockFloerGeometry P J hJ degree) n X d₀.val
local notation "Pair" => FloerGeometry.stripDataAtEnd (blockFloerGeometry P J hJ degree) X i
local notation "S" => harmonicPolygonSobolevData d₀.val hn δ
local notation "out" => decide (i=0)
local notation "U" => endHalfStrip out
local notation "Γ" => AffineEndRadii.chartCoordinate (R) i
local notation "Tube" => F.tube G φ (FloerGeometry.sideLabels X)
local notation "Trace" => F.planes G φ (FloerGeometry.sideLabels X) hSide
local notation "lower" => Fin.cases (X 0) (fun j ↦ X (Fin.castSucc j)) i
local notation "upper" => Fin.cases (X (Fin.last n)) (fun j ↦ X (Fin.succ j)) i
local notation "L" a => V2.decoratedLabels G a
local notation "time" b => (if b then (1 : ℝ) else 0)
local notation "W" => PolygonW1p (S) d₀.val (Trace) 4
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

omit [Fintype V] in
/-- The harmonic frame agrees with the literal block polygon end frame
on the entire closed strip, so their interior first jets are identical. -/
theorem graphPolygonEndChartFrame_eqOn_harmonic
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ,Fibre) Mₛ Fibre ∞) :
    EqOn (fun q : Point ↦ chartFibreFDeriv
      (polygonEndChartTube Pair ψ ((K).endChart i).toFun (Tube)) q 0)
      (fun q : Point ↦ chartFibreFDeriv (polygonEndChartTube Pair ψ (e) (Tube)) q 0)
      closedStrip := by
  intro q hq
  have he := blockFloerGeometry_chart d₀.val hn P X J hJ degree i hq
  have hFun : (fun v : Fibre ↦ polygonEndChartTube Pair ψ ((K).endChart i).toFun (Tube) (q,v)) =
      fun v : Fibre ↦ polygonEndChartTube Pair ψ (e) (Tube) (q,v) := by
    funext v
    simp only [polygonEndChartTube,he]
  change fderiv ℝ (fun v ↦ polygonEndChartTube Pair ψ ((K).endChart i).toFun (Tube) (q,v)) 0 =
    fderiv ℝ (fun v ↦ polygonEndChartTube Pair ψ (e) (Tube) (q,v)) 0
  rw [hFun]

/-- Beyond a common true cut the forward and inverse chart frames define the
literal read and write maps, for any two deeper seam cutoffs. The statements
retain the original weighted raw jet representatives. -/
theorem exists_harmonicGraphEnd_sourceMaps
    (bg : d₀.val.surface →ᵇ (Z × (Z × Z)))
    (hbg : ∀ w : d₀.val.surface, bg w = polygonFeatureFirstJet d₀.val (S) F.features w.val)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ,Fibre) Mₛ Fibre ∞) (c : StripTransverseModel Fibre)
    (hLower : ψ.toOpenPartialHomeomorph.IsImage (L lower) c.lowerPlane)
    (hUpper : ψ.toOpenPartialHomeomorph.IsImage (chordFlow Pair 0 1 ⁻¹' L upper) c.upperPlane)
    {a : Mₛ} (ha : a ∈ ψ.source) (hzero : ψ a = 0)
    (hLim : Tendsto (chordFlowRawEnd Pair (u ∘ (e))) (endFilter out ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 a)) :
    ∃ start ≥ (1 : ℝ), ∀ (r l : ℝ), start < r → start < l →
      let C := fun q : Point ↦ chartFibreFDeriv (polygonEndChartTube Pair ψ (e) (Tube)) q 0
      let A := fun q : Point ↦ stripTailModelCutoff out r q • C q
      let B := fun q : Point ↦ stripTailModelCutoff out l q • (C q).inverse
      ∃ read : (W) →L[ℝ] StripW1p δ c.planes 4,
      ∃ write : StripW1p δ c.planes 4 →L[ℝ] (W),
      (∀ v : (W), ((read v).val : Point → Fibre × Fibre × Fibre) =ᵐ[(μ)]
        (endInterior i).indicator (fun q ↦ stripFibreJetField A q
          (v.val (((K).endChart i).toFun q)))) ∧
      (∀ v : StripW1p δ c.planes 4, ((write v).val : ℂ → Fibre × Fibre × Fibre) =ᵐ[(S).measure]
        (endImage ((K).endChart i)).indicator (fun z ↦ stripFibreJetField B ((Γ) z)
          (v.val ((Γ) z)))) := by
  obtain ⟨start,hStart,M,hM,hC,hI,hInv,hSource,hBound⟩ := exists_bounded_graphPolygonEndChartFrame
    G φ (FloerGeometry.sideLabels X) hn d₀ δ F Pair i ψ bg hbg ha hzero hLim
  refine ⟨start,hStart,fun r l hr hl ↦ ?_⟩
  let C := fun q : Point ↦ chartFibreFDeriv (polygonEndChartTube Pair ψ (e) (Tube)) q 0
  let Ci := fun q : Point ↦ (C q).inverse
  let A := fun q : Point ↦ stripTailModelCutoff out r q • C q
  let B := fun q : Point ↦ stripTailModelCutoff out l q • Ci q
  have hBoundC (q : Point) (hq : q ∈ openStrip) (hq' : start < signedStripTailLength out q) :
      ‖C q‖ + ‖fderiv ℝ C q‖ ≤ M :=
    (le_add_of_nonneg_right (norm_nonneg (Ci q))).trans
      ((le_add_of_nonneg_right (norm_nonneg (fderiv ℝ Ci q))).trans (hBound q hq hq'))
  have hBoundI (q : Point) (hq : q ∈ openStrip) (hq' : start < signedStripTailLength out q) :
      ‖Ci q‖ + ‖fderiv ℝ Ci q‖ ≤ M := by
    have h := hBound q hq hq'
    linarith [norm_nonneg (C q),norm_nonneg (fderiv ℝ C q)]
  obtain ⟨hA,⟨BA,_,hBA⟩,hAzero,_⟩ := exists_bounded_stripTailCutoffFrame out hr C hC hM.le hBoundC
  obtain ⟨hB,⟨BB,_,hBB⟩,hBzero,_⟩ := exists_bounded_stripTailCutoffFrame out hl Ci hI hM.le hBoundI
  have hLength (q : Point) : signedEndLength i q = signedStripTailLength out q := by
    by_cases hi : i=0 <;> simp [signedEndLength,signedStripTailLength,hi]
  have hZA (q : Point) (_ : q ∈ closedStrip) (hq : signedEndLength i q ≤ r) : A q = 0 :=
    hAzero q (hLength q ▸ hq)
  have hZB (q : Point) (_ : q ∈ closedStrip) (hq : signedEndLength i q ≤ l) : B q = 0 :=
    hBzero q (hLength q ▸ hq)
  have hChart : EqOn ((K).endChart i).toFun (e) U :=
    fun _ hq ↦ blockFloerGeometry_chart d₀.val hn P X J hJ degree i hq.2
  have hSides (b : Bool) (s : ℝ) (hs : (s,time b) ∈ U) :
      ((K).endChart i).toFun (s,time b) ∈ d₀.val.side (harmonicEndSideIndex i b) :=
    (hChart hs).symm ▸ harmonicGraphEnd_map_side hn d₀ i b hs
  have hTrace (b : Bool) (s : ℝ) (hs : (s,time b) ∈ U)
      (hp : start < signedStripTailLength out (s,time b)) (v : Fibre) :
      C (s,time b) v ∈ c.planes b s ↔
        v ∈ (Trace) (harmonicEndSideIndex i b) ((e) (s,time b)) :=
    harmonicGraphEndChartFrame_mem_plane G φ hn d₀ X F hSide P J hJ degree i ψ c
      hLower hUpper b hs (hSource _ ⟨hp,hs.2⟩) v
  have hPlaneA (b : Bool) (s : ℝ) (hs : (s,time b) ∈ U) :
      MapsTo (A (s,time b)) ((Trace) (harmonicEndSideIndex i b) (((K).endChart i).toFun (s,time b)))
        (c.planes b s) := by
    rw [hChart hs]
    apply stripTailCutoffFrame_maps_plane out r
    intro hp v hv
    exact (hTrace b s hs (hr.trans_le hp) v).2 hv
  have hPlaneB (b : Bool) (s : ℝ) (hs : (s,time b) ∈ U) :
      MapsTo (B (s,time b)) (c.planes b s)
        ((Trace) (harmonicEndSideIndex i b) (((K).endChart i).toFun (s,time b))) := by
    rw [hChart hs]
    apply stripTailCutoffFrame_maps_plane out l
    intro hp v hv
    have hd := hl.trans_le hp
    apply (hTrace b s hs hd (Ci (s,time b) v)).1
    rw [(hInv _ ⟨hd,hs.2⟩).self_apply_inverse]
    exact hv
  obtain ⟨hS,hEnd⟩ := blockFloerGeometry_harmonicSobolev P J hJ degree X d₀.val hn δ
  let positive := zero_lt_one.trans_le hStart
  let read := readEndW1p (K) i hS hEnd 4 (Trace) c.planes A hA BA hBA
    (positive.trans hr) hZA (harmonicEndSideIndex i) hSides hPlaneA
  let write := writeEndW1p (K) (R) i hChart hS hEnd 4 (Trace) c.planes B hB BB hBB
    (positive.trans hl) hZB (harmonicEndSideIndex i) hSides hPlaneB
  refine ⟨read,write,fun v ↦ ?_,fun v ↦ ?_⟩
  · exact (readEndW1p_ae (K) i hS hEnd 4 (Trace) c.planes A hA BA hBA
      (positive.trans hr) hZA (harmonicEndSideIndex i) hSides hPlaneA v).trans
        (EventuallyEq.of_eq (by
          simp only [stripFibreJetField_apply]
          rfl))
  · exact (writeEndW1p_ae (K) (R) i hChart hS hEnd 4 (Trace) c.planes B hB BB hBB
      (positive.trans hl) hZB (harmonicEndSideIndex i) hSides hPlaneB v).trans
        (EventuallyEq.of_eq (by
          simp only [stripFibreJetField_apply]
          rfl))

end JainFirst.Floer.V4
