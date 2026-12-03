module

public import JainFirst.Pairwise.TrineSpatialIndexAxisGram
public import JainFirst.Pairwise.TrineSpatialIndexTraceFeatureTails
import all JainFirst.Pairwise.TrineSpatialMaslovPlaneReadout
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame

/-!
# Actual orthogonal projections of the normalized moving trace planes

The same exact three axes span the transported finite trace and the compact
end trace. Their coefficients are genuinely smooth in the real cylindrical
variables. Thus the orthogonal projection is smooth by the Gram projection
formula on injective coefficient maps.
-/

@[expose] public noncomputable section

open Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option pp.sorrySource true

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Q" => ChordInterval × ChordInterval
local notation "Pt" => ℝ × ℝ
local notation "R³" => Fin 3 → ℝ
local notation "Ambient" => Fin 3 → Vec3
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "dι" => mfderiv I₃ Iₐ trineSpatialInclusion
local notation "Feat" => TrineSpatialFeatures
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "edge" j:max => (ite (j = true) chordFinish chordStart : ChordInterval)
local notation "B" => trineArcBrane
attribute [local instance] complexEuclideanRealInnerProduct

variable (f : C(Q, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))
  (A : ∀ q : Q, TangentSpace I₃ (f q) ≃L[ℝ] H)
  (hEdge : ∀ (j : Bool) (t : I), f (t, edge j) ∈ (B j).support)

local notation "E" => trineMaslovSpatialReadout f T A

/-- The actual normalized trace at every compact horizontal edge point. -/
def trineSpatialIndexNormalizedCompactTrace (j : Bool) (t : I) : Submodule ℝ H :=
  (trineSpatialIndexCompactTracePlane f T hEdge j t).map (E (t, edge j)).toLinearMap

theorem trineSpatialIndexNormalizedCompactTrace_finite (j : Bool) (s : ℝ) :
    trineSpatialIndexNormalizedCompactTrace f T A hEdge j (stripParameter s) =
      trineMaslovNormalizedPlanes f T A hEdge j s := rfl

variable (vel : Bool → Ambient → R³ →L[ℝ] Ambient)
  (hSpan : ∀ (j : Bool) (x : TrineProduct) (v : TangentSpace I₃ x),
    (B j).TangentAt x v → ∃ a : R³, vel j (trineSpatialInclusion x) a = (dι x) v)

/-- Exact coefficients of the three axes in the normalized tangent model. -/
def trineSpatialIndexNormalizedAxisFrame (j : Bool) (t : I) : R³ →L[ℝ] H :=
  (E (t, edge j)).toContinuousLinearMap.comp
    (trineSpatialIndexAxisGram f (vel j) (trineSpatialFeatures f T (t, edge j)))

include hSpan in
/-- Each measured three-column frame is injective and has precisely the
actual normalized trace plane as its range. -/
theorem trineSpatialIndexNormalizedAxisFrame_range_and_injective (j : Bool) (t : I) :
    (trineSpatialIndexNormalizedAxisFrame f T A vel j t).range =
        trineSpatialIndexNormalizedCompactTrace f T A hEdge j t ∧
      Injective (trineSpatialIndexNormalizedAxisFrame f T A vel j t) := by
  let q : Q := (t, edge j)
  let G := trineSpatialIndexAxisGram f (vel j) (trineSpatialFeatures f T q)
  have hG := trineSpatialIndexAxisGram_range_and_injective f T hEdge j t (vel j) (hSpan j (f q))
  refine ⟨?_, (E q).injective.comp hG.2⟩
  change ((E q).toLinearMap.comp G.toLinearMap).range =
    (trineSpatialIndexCompactTracePlane f T hEdge j t).map (E q).toLinearMap
  rw [LinearMap.range_comp, show G.range = _ from hG.1]

/-- The measured physical readout in the true finite strip coordinates. -/
def trineSpatialIndexCylindricalReadout (z : Pt) : Fibre →L[ℝ] H :=
  (trineMaslovSpatialReadout f T A
    (Floer.stripParameter z.1, Floer.chordParameter z.2)).toContinuousLinearMap

variable (hf : ContMDiffOn 𝓘(ℝ, Pt) I₃ ∞ (Floer.stripMap f) Floer.closedStrip)
  (hVel : ∀ j, ContDiff ℝ ∞ (vel j))
  (hEc : ContDiffOn ℝ ∞ (trineSpatialIndexCylindricalReadout f T A) Floer.closedStrip)

include hf hVel hEc in
/-- The finite normalized coefficients are genuinely smooth in the real
longitudinal variable, under the measured within-strip readout smoothness. -/
theorem contDiff_trineSpatialIndexNormalizedAxisFrame (j : Bool) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ trineSpatialIndexNormalizedAxisFrame f T A vel j (stripParameter s)) := by
  let τ : ℝ := edge j
  have hτ : τ ∈ Icc (0 : ℝ) 1 := (edge j).property
  have hτp : chordParameter τ = edge j := projIcc_of_mem zero_le_one hτ
  let e (s : ℝ) : Pt := (s, τ)
  have he : ContDiff ℝ ∞ e := contDiff_id.prodMk contDiff_const
  have hMap : MapsTo e univ Floer.closedStrip := fun _ _ ↦ hτ
  have hE : ContDiff ℝ ∞ (fun s : ℝ ↦ (E (stripParameter s, edge j)).toContinuousLinearMap) := by
    refine contDiffOn_univ.mp ((hEc.comp he.contDiffOn hMap).congr ?_)
    intro s _
    change (E (stripParameter s, edge j)).toContinuousLinearMap =
      (E (stripParameter s, chordParameter τ)).toContinuousLinearMap
    rw [hτp]
  have hT : ContDiff ℝ ∞ (fun s : ℝ ↦ trineSpatialFeatures f T (stripParameter s, edge j)) := by
    refine contDiffOn_univ.mp (((contDiffOn_trineSpatialResidualFeatureMap f T hf).comp
      he.contDiffOn hMap).congr ?_)
    intro s _
    exact trineSpatialIndexTraceFeature_eq_finite f T j (s, τ)
  have hK : ContDiff ℝ ∞ (fun s : ℝ ↦
      trineSpatialIndexAxisGram f (vel j) (trineSpatialFeatures f T (stripParameter s, edge j))) :=
    contDiffOn_univ.mp ((contDiffOn_trineSpatialIndexAxisGram f (vel j) (hVel j)).comp
      hT.contDiffOn (fun s _ ↦ trineSpatialFeatures_mem_indexGramDomain f T (stripParameter s, edge j)))
  exact hE.clm_comp hK

include hSpan hf hVel hEc in
/-- The star projections are smooth for the actual normalized curved
boundary planes, not for substitute subspaces. -/
theorem contDiff_trineSpatialIndexNormalizedTraceProjection (j : Bool) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ (trineMaslovNormalizedPlanes f T A hEdge j s).starProjection) := by
  let L (s : ℝ) := trineSpatialIndexNormalizedAxisFrame f T A vel j (stripParameter s)
  have hL : ContDiff ℝ ∞ L := contDiff_trineSpatialIndexNormalizedAxisFrame f T A vel hf hVel hEc j
  have hR (s : ℝ) : (L s).range = trineMaslovNormalizedPlanes f T A hEdge j s :=
    (trineSpatialIndexNormalizedAxisFrame_range_and_injective f T A hEdge vel hSpan j (stripParameter s)).1.trans
      (trineSpatialIndexNormalizedCompactTrace_finite f T A hEdge j s)
  have hI (s : ℝ) : Injective (L s) :=
    (trineSpatialIndexNormalizedAxisFrame_range_and_injective f T A hEdge vel hSpan j (stripParameter s)).2
  have hEq : (fun s ↦ (L s).range.starProjection) =
      (fun s ↦ (trineMaslovNormalizedPlanes f T A hEdge j s).starProjection) :=
    funext fun s ↦ congrArg (fun U : Submodule ℝ H ↦ U.starProjection) (hR s)
  rw [← hEq]
  exact contDiff_iff_contDiffAt.mpr fun s ↦ hL.contDiffAt.starProjection_range (hI s)

end JainFirst.Pairwise.TrineAmbient
