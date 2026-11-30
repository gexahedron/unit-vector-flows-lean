module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonEndFrameBounds
public import JainFirst.Native.StripAnalysis.StripChartOutputFactorBounds
public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateStructure
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-! The actual output and inverse output changes of coordinates for the
constant-plane collar operator are bounded in the original target norm.

Corrected copy (gate2-centre) of `V4.exists_bounded_graphPolygonEndTargetFrames`
(`Floer/V4/PolygonCharts/GraphPolygonEndTargetFrames.lean`), which no longer compiles: its two
`ext v` steps now descend into the `EuclideanSpace` fibre coordinates. Here they are
`ContinuousLinearMap.ext`; the statement is unchanged. -/

public noncomputable section

open Filter Function Manifold Matrix Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.Polygon.Centre

open JainFirst.Floer.V4

open Floer JainFirst.Analysis JainFirst.NativeInterface JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {V E : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (F : GraphPolygonReferenceField d₀.val u)
  (P : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  (i : Fin (n+1))
  (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
    𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
    (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "Mₛ" => (D → UnitSphere)
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "Point" => (ℝ × ℝ)
local notation "S" => harmonicPolygonSobolevData d₀.val hn δ
local notation "R" => harmonicAffineEndRadii d₀.val hn
local notation "e" => StripLikeEnd.toFun (AffineEndRadii.chart (R) i)
local notation "out" => decide (i=0)
local notation "len" => signedStripTailLength out
local notation "y" => chordFlowRawEnd P (u ∘ (e))

/-- On the same true end, the actual full output change and its inverse are
smooth and bounded. These are the factors used in the weighted target
multipliers. -/
theorem exists_bounded_graphPolygonEndTargetFrames'
    (J : SmoothAlmostComplexStructure Iₛ Mₛ)
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    (bg : d₀.val.surface →ᵇ (Z × (Z × Z)))
    (hbg : ∀ w : d₀.val.surface, bg w = polygonFeatureFirstJet d₀.val (S) F.features w.val)
    {a : Mₛ} (ha : a ∈ ψ.source) (hzero : ψ a = 0)
    (hLim : Tendsto (y) (endFilter out ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 a)) :
    ∃ start ≥ (1 : ℝ), ∃ B > 0,
      let Deep : Set Point := {q | start < (len) q} ∩ closedStrip
      let C := fun q : Point ↦ chartFibreFDeriv (polygonEndChartTube P ψ (e) (F.tube G φ labels)) q 0
      let A := stripEndChartPrincipal J ψ (y)
      let T := fun q ↦ (A q).comp (C q)
      let Ti := fun q ↦ (C q).inverse.comp (-A q)
      ContDiffOn ℝ ∞ T Deep ∧ ContDiffOn ℝ ∞ Ti Deep ∧
      (∀ q ∈ Deep, (T q).IsInvertible ∧ (T q).inverse = Ti q) ∧
      ∀ q ∈ openStrip, start < (len) q → ‖T q‖ + ‖Ti q‖ ≤ B := by
  obtain ⟨r,hr,B,hB,hC,hCi,hInv,hψ,hBound⟩ :=
    exists_bounded_graphPolygonEndChartFrame G φ labels hn d₀ δ F P i ψ bg hbg ha hzero hLim
  obtain ⟨l,_,M,hM,hA_bound⟩ := exists_bounded_stripEndChartPrincipal_tail out J ψ (y) ha hLim
  let start := max r l
  have hStart : 1 ≤ start := hr.trans (le_max_left _ _)
  let Deep : Set Point := {q | start < (len) q} ∩ closedStrip
  let C := fun q : Point ↦ chartFibreFDeriv (polygonEndChartTube P ψ (e) (F.tube G φ labels)) q 0
  let Ci := fun q : Point ↦ (C q).inverse
  let A := stripEndChartPrincipal J ψ (y)
  let T := fun q ↦ (A q).comp (C q)
  let Ti := fun q ↦ (Ci q).comp (-A q)
  have hSub : Deep ⊆ {q | r < (len) q} ∩ closedStrip :=
    fun q hq ↦ ⟨(le_max_left r l).trans_lt hq.1,hq.2⟩
  have hHalf : Deep ⊆ endHalfStrip out := by
    intro q hq
    have hPos : 0 < (len) q := zero_lt_one.trans (hStart.trans_lt hq.1)
    by_cases hi : i = 0
    · have hs : 0 < -q.1 := by simpa [signedStripTailLength,hi] using hPos
      exact ⟨by simpa [hi] using (neg_nonneg.mp hs.le),hq.2⟩
    · exact ⟨by simpa [hi,signedStripTailLength] using hPos.le,hq.2⟩
  have hYS : MapsTo (y) Deep ψ.source := fun q hq ↦ hψ q (hSub hq)
  have hE : ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (u ∘ (e)) (endHalfStrip out) :=
    hu.comp ((R).chart i).smooth.contMDiffOn ((R).chart i).mapsTo_surface
  have hy := (contMDiffOn_chordFlowRawEnd P (sphereProductForm_isSymplectic D).isNondegenerate hE).mono hHalf
  have hCoord : ContDiffOn ℝ ∞ (ψ ∘ (y)) Deep := (ψ.contMDiffOn.comp hy hYS).contDiffOn
  have hA : ContDiffOn ℝ ∞ A Deep := (contDiffOn_partialChartStructure J ψ).comp hCoord
    (fun q hq ↦ ψ.map_source (hYS hq))
  refine ⟨start,hStart,2*B*M,by positivity,?_⟩
  change ContDiffOn ℝ ∞ T Deep ∧ ContDiffOn ℝ ∞ Ti Deep ∧
    (∀ q ∈ Deep, (T q).IsInvertible ∧ (T q).inverse = Ti q) ∧
    ∀ q ∈ openStrip, start < (len) q → ‖T q‖ + ‖Ti q‖ ≤ _
  refine ⟨hA.clm_comp (hC.mono hSub),(hCi.mono hSub).clm_comp hA.neg,?_,?_⟩
  · intro q hq
    have hCy := hInv q (hSub hq)
    have hqa : ψ ((y) q) ∈ ψ.target := ψ.map_source (hYS hq)
    have hχ : MDifferentiableAt Iₛ 𝓘(ℝ,Fibre) ψ (ψ.symm (ψ ((y) q))) :=
      ψ.mdifferentiableAt (by simp) ((ψ.left_inv (hYS hq)).symm ▸ hYS hq)
    have hχi : MDifferentiableAt 𝓘(ℝ,Fibre) Iₛ ψ.symm (ψ ((y) q)) :=
      ψ.symm.mdifferentiableAt (by simp) hqa
    have hSq (v : Fibre) : A q (A q v) = -v := by
      simpa only [A,stripEndChartPrincipal,Function.comp_apply,
        SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
          (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply
            ψ.toOpenPartialHomeomorph hqa hχ hχi v
    have hL : (T q).comp (Ti q) = ContinuousLinearMap.id ℝ Fibre := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change A q (C q (Ci q (-(A q v)))) = v
      rw [hCy.self_apply_inverse,map_neg,hSq,neg_neg]
    have hR : (Ti q).comp (T q) = ContinuousLinearMap.id ℝ Fibre := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change Ci q (-(A q (A q (C q v)))) = v
      rw [hSq,neg_neg,hCy.inverse_apply_self]
    exact ⟨ContinuousLinearMap.IsInvertible.of_inverse hL hR,ContinuousLinearMap.inverse_eq hL hR⟩
  · intro q hq hq'
    have hJb := hA_bound q (Ioo_subset_Icc_self hq) ((le_max_right r l).trans_lt hq')
    have hf := hBound q hq ((le_max_left r l).trans_lt hq')
    have hCv : ‖C q‖ ≤ B := by
      linarith only [hf,norm_nonneg (fderiv ℝ C q),norm_nonneg (Ci q),norm_nonneg (fderiv ℝ Ci q)]
    have hCiv : ‖Ci q‖ ≤ B := by
      linarith only [hf,norm_nonneg (C q),norm_nonneg (fderiv ℝ C q),norm_nonneg (fderiv ℝ Ci q)]
    have hT : ‖T q‖ ≤ M * B :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hJb hCv (norm_nonneg _) hM.le)
    have hTi : ‖Ti q‖ ≤ B * M := by
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hCiv ((norm_neg (A q)).le.trans hJb) (norm_nonneg _) hB.le)
    exact (add_le_add hT hTi).trans_eq (by ring)

end JainFirst.Unconditional.Polygon.Centre
