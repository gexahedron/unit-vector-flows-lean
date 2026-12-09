module

public import JainFirst.Pairwise.TrineSpatialCompactTubeCentralFrame
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
public import JainFirst.Floer.V4.PairExistence.SpatialGramInverse
import all JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Pairwise.TrineSpatialCompactTubeFormula
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Physical finite feature domain for the actual trine chart

The unrestricted ambient tube is the very same rotation formula as the
literal native tuple chart. The ambient sphere retraction and the actual
vertical derivative give one smooth finite-feature domain on a uniform ball.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 TrineReindex

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "P" => (Fin 3 → UnitSphere)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Indexed" => (Fin 3 → EuclideanSpace ℝ (Fin 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

/-- Actual transverse time, physical sphere positions, and rotation matrices. -/
abbrev TrineSpatialFeatures :=
  ℝ × ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → Matrix (Fin 3) (Fin 3) ℝ))

/-- The actual feature value and its two finite cylindrical derivatives. -/
abbrev TrineSpatialJetFeatures := TrineSpatialFeatures × (TrineSpatialFeatures × TrineSpatialFeatures)

local notation "Features" => TrineSpatialFeatures
local notation "Jets" => TrineSpatialJetFeatures

/-- Actual inclusion of the native target into the three physical vector factors. -/
def trineSpatialInclusion : TrineProduct → Ambient := sphereProductInclusion (Fin 3) ∘ toPi

/-- The smooth physical retraction, on the nonzero-coordinate neighbourhood. -/
def trineSpatialNormalize : Ambient → TrineProduct := toTuple ∘ sphereProductNormalize (Fin 3)

theorem contMDiff_trineSpatialInclusion : ContMDiff I₃ Iₐ ∞ trineSpatialInclusion :=
  (sphereProductInclusion_contMDiff (Fin 3)).comp contMDiff_toPi

theorem contMDiffOn_trineSpatialNormalize :
    ContMDiffOn Iₐ I₃ ∞ trineSpatialNormalize (sphereProductAmbientOpen (Fin 3) : Set Ambient) :=
  contMDiff_toTuple.comp_contMDiffOn (contMDiffOn_sphereProductNormalize (Fin 3))

theorem trineSpatialInclusion_mem_ambientOpen (x : TrineProduct) :
    trineSpatialInclusion x ∈ sphereProductAmbientOpen (Fin 3) :=
  sphereProductInclusion_mem_ambientOpen (Fin 3) (toPi x)

@[simp] theorem trineSpatialNormalize_inclusion (x : TrineProduct) :
    trineSpatialNormalize (trineSpatialInclusion x) = x := by
  change toTuple (sphereProductNormalize (Fin 3) (sphereProductInclusion (Fin 3) (toPi x))) = x
  rw [sphereProductNormalize_inclusion, toTuple_toPi]

variable (f : C(Square, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))

/-- The true original-frame ambient tube in the actual native domain model. -/
def trineSpatialResidualAmbient (p : Features × Fibre) : Ambient :=
  trineSpatialAmbientFeature f (p.1, trineSpatialFibreEquiv p.2)

theorem contDiff_trineSpatialResidualAmbient : ContDiff ℝ ∞ (trineSpatialResidualAmbient f) :=
  (contDiff_trineSpatialAmbientFeature f).comp (contDiff_fst.prodMk
    (trineSpatialFibreEquiv.toContinuousLinearMap.contDiff.comp contDiff_snd))

theorem trineSpatialResidualAmbient_eq_compactTube (q : Square) (v : Fibre) :
    trineSpatialResidualAmbient f (trineSpatialFeatures f T q, v) =
      trineSpatialInclusion (trineSpatialCompactTube f T (q, v)) := by
  have h := congrFun (trineSpatialAmbientFeature_eq_tube f T q) (trineSpatialFibreEquiv v)
  change _ = sphereProductInclusion (Fin 3)
    (toPi (toTuple (trineSpatialCompactIndexedTube f T (q, trineSpatialFibreEquiv v))))
  rw [toPi_toTuple]
  exact h

/-- Finite physical features on the actual closed strip, without untwisting. -/
def trineSpatialResidualFeatureMap (w : Point) : Features :=
  trineSpatialFeatures f T (stripParameter w.1, chordParameter w.2)

theorem trineSpatialResidualFeatureMap_time {w : Point} (hw : w ∈ closedStrip) :
    (trineSpatialResidualFeatureMap f T w).1 = w.2 :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one hw)

theorem contDiffOn_trineSpatialResidualFeatureMap
    (hf : ContMDiffOn 𝓘(ℝ, Point) I₃ ∞ (stripMap f) closedStrip) :
    ContDiffOn ℝ ∞ (trineSpatialResidualFeatureMap f T) closedStrip := by
  let X (z : Point) := fun i : Fin 3 ↦ ofLp (stripMap (trineSpatialIndexedMap f) z i : Vec3)
  let U := trineSpatialIndexedMap f
  have hX : ContDiffOn ℝ ∞ X closedStrip := by
    apply contDiffOn_pi.2
    intro i
    have hi : ContMDiff Iπ (𝓡 2) ∞ (fun q : P ↦ q i) := contMDiff_apply (i := i)
    exact ((contMDiff_unitSphere_raw.comp (hi.comp contMDiff_toPi)).comp_contMDiffOn hf).contDiffOn
  have hM := T.matrixMap_smooth
  refine (contDiff_snd.contDiffOn.prodMk (hX.prodMk hM)).congr ?_
  intro w hw
  exact Prod.ext (trineSpatialResidualFeatureMap_time f T hw) rfl

/-- The true first jet of physical features in finite cylindrical coordinates. -/
def trineSpatialResidualJetAt (w : Point) : Jets :=
  let z := trineSpatialResidualFeatureMap f T
  (z w, (fderivWithin ℝ z closedStrip w (1, 0), fderivWithin ℝ z closedStrip w (0, 1)))

/-- Forget the two horizontal jet coordinates when taking vertical derivatives. -/
def trineSpatialResidualPrimary (p : Jets × Fibre) : Features × Fibre := (p.1.1, p.2)

theorem contDiff_trineSpatialResidualPrimary {n : ℕ∞ω} : ContDiff ℝ n trineSpatialResidualPrimary :=
  (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd

/-- Actual ambient vertical derivative after regrouping the chart's model tangent. -/
theorem trineSpatialResidualVertical_eq_indexed (p : Features × Fibre) (v : Fibre) :
    fiberDerivative (trineSpatialResidualAmbient f) p v =
      fiberDerivative (trineSpatialAmbientFeature f) (p.1, trineSpatialFibreEquiv p.2)
        (trineSpatialFibreEquiv v) := by
  let L := trineSpatialFibreEquiv.toContinuousLinearMap
  let G := fun a : Indexed ↦ trineSpatialAmbientFeature f (p.1, a)
  have hG := hasFDerivAt_fiberDerivative (trineSpatialAmbientFeature f)
    (p := (p.1, L p.2)) ((contDiff_trineSpatialAmbientFeature f).differentiable (by simp) _)
  have h := hG.comp p.2 L.hasFDerivAt
  have h' := hasFDerivAt_fiberDerivative (trineSpatialResidualAmbient f)
    (p := p) ((contDiff_trineSpatialResidualAmbient f).differentiable (by simp) _)
  exact DFunLike.congr_fun (h'.unique h) v

theorem trineSpatialResidualVertical_injective_center (q : Square) :
    Injective (fiberDerivative (trineSpatialResidualAmbient f) (trineSpatialFeatures f T q, 0)) := by
  intro v w h
  apply trineSpatialFibreEquiv.injective
  apply trineSpatialFiberDerivative_center_injective f T q
  simpa only [trineSpatialResidualVertical_eq_indexed, map_zero] using h

/-- The actual ambient open domain of the vertical Gram inverse and normalization. -/
def trineSpatialResidualDomain : Set (Features × Fibre) :=
  {b | Injective (fiberDerivative (trineSpatialResidualAmbient f) b) ∧
    trineSpatialResidualAmbient f b ∈ sphereProductAmbientOpen (Fin 3)}

/-- Hilbert coordinates used internally by the inverse, not changing the native model. -/
def trineSpatialResidualFibreHilbert : Fibre ≃L[ℝ] PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) :=
  trineSpatialFibreEquiv.trans (PiLp.continuousLinearEquiv 2 ℝ _).symm

def trineSpatialResidualAmbientHilbert : Ambient ≃L[ℝ] PiLp 2 (fun _ : Fin 3 ↦ Vec3) :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm

theorem contDiff_trineSpatialResidualVertical :
    ContDiff ℝ ∞ (fiberDerivative (trineSpatialResidualAmbient f)) :=
  (contDiff_infty_iff_fderiv.1 (contDiff_trineSpatialResidualAmbient f)).2.clm_comp contDiff_const

theorem isOpen_trineSpatialResidualDomain : IsOpen (trineSpatialResidualDomain f) := by
  exact ((isOpen_spatialGramDomain trineSpatialResidualFibreHilbert trineSpatialResidualAmbientHilbert).preimage
      (contDiff_trineSpatialResidualVertical f).continuous).inter
    ((sphereProductAmbientOpen (Fin 3)).isOpen.preimage (contDiff_trineSpatialResidualAmbient f).continuous)

/-- One neighbourhood of the exact compactified feature image works on a
single uniform positive-radius native displacement ball. -/
theorem exists_trineSpatialResidualDomain :
    ∃ (U : Set Features) (r : ℝ), IsOpen U ∧ 0 < r ∧
      range (trineSpatialFeatures f T) ⊆ U ∧ U ×ˢ ball (0 : Fibre) r ⊆ trineSpatialResidualDomain f := by
  let K := range (trineSpatialFeatures f T)
  have hK : IsCompact K := isCompact_range (trineSpatialFeatures f T).continuous
  have hcenter : K ×ˢ {(0 : Fibre)} ⊆ trineSpatialResidualDomain f := by
    rintro ⟨z, v⟩ ⟨⟨q, rfl⟩, hv⟩
    have he : v = 0 := hv
    subst v
    refine ⟨trineSpatialResidualVertical_injective_center f T q, ?_⟩
    rw [trineSpatialResidualAmbient_eq_compactTube f T q 0]
    exact trineSpatialInclusion_mem_ambientOpen _
  obtain ⟨U, W, hU, hW, hKU, h0W, hprod⟩ := generalized_tube_lemma hK isCompact_singleton
    (isOpen_trineSpatialResidualDomain f) hcenter
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds (h0W rfl))
  exact ⟨U, r, hU, hr, hKU, fun _ hb ↦ hprod ⟨hb.1, hball hb.2⟩⟩

end JainFirst.Pairwise.TrineAmbient
