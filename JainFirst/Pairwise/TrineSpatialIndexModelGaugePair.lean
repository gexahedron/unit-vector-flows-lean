module

public import JainFirst.Pairwise.TrineSpatialIndexActualPair
public import JainFirst.Pairwise.TrineSpatialIndexLimitInvertibility

/-!
# The actual normalized pair from two chosen physical model gauges

A gauge written in the original spatial model determines a native tangent
readout. The precise inverse-flow chord formulas make the two physical
readouts agree, even when the spatial frames are different. The choice of
small weight follows from native nondegeneracy and the actual end model,
not from any separately assumed Fredholm or index assertion.
-/

public noncomputable section

open Complex Filter Function Manifold TauCeti
open scoped ContDiff ENNReal Manifold Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface Native.Slice.Block Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Q" => ChordInterval × ChordInterval
local notation "Pt" => ℝ × ℝ
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "edge" j:max => (ite (j = true) chordFinish chordStart : ChordInterval)
local notation "side" out:max => (ite (out = true) chordStart chordFinish : ChordInterval)
local notation "tail" out:max => (ite (out = true) (atBot : Filter ℝ) atTop)
local notation "B" => trineArcBrane
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Symplecticity in the original model becomes symplecticity of the actual
native tangent readout. -/
theorem trineSpatialIndexNativeNormalizedFrame_area_of_model
    (f : C(Q, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))
    (G : Q → Fibre ≃L[ℝ] H) (form : SymplecticForm H)
    (hform : ∀ v w, (inner ℂ v w).im = form v w)
    (hG : ∀ q v w, (inner ℂ (G q v) (G q w)).im = trineSpatialModelSymplecticForm f v w)
    (q : Q) (v w : TangentSpace I₃ (f q)) :
    form (trineSpatialIndexNativeNormalizedFrame f T G q v)
      (trineSpatialIndexNativeNormalizedFrame f T G q w) = trineProductForm.eval₂ (f q) v w := by
  let C := trineSpatialCenterFrame f T q
  change form (G q (C.symm v)) (G q (C.symm w)) = _
  rw [← hform, hG]
  rw [← trineSpatialCenterFrame_symplectic f T q, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u v : Strip D input output)
  (T : StripProductTransport (trineSpatialIndexedMap u.map))
  (S : StripProductTransport (trineSpatialIndexedMap v.map))
  (G₀ G₁ : Q → Fibre ≃L[ℝ] H)

local notation "A₀" => trineSpatialIndexNativeNormalizedFrame u.map T G₀
local notation "A₁" => trineSpatialIndexNativeNormalizedFrame v.map S G₁
local notation "PL" => trineMaslovNormalizedPlanes u.map T A₀ (trineMaslovStripSupport u)
local notation "QL" => trineMaslovNormalizedPlanes v.map S A₁ (trineMaslovStripSupport v)
local notation "chord" out:max => (ite (out = true) output input)

/-- Given the two genuine selected model gauges, the actual normalized
pair has the native closed index for every common sufficiently small
nonnegative weight. Native transversality and the actual inverse end
operators are constructed in the proof. -/
theorem exists_trineSpatial_actualPair_indexDifference_of_modelGauge
    (hND : V2.NondegeneratePair (I₀ := (B false).model) (I₁ := (B true).model)
      D ambientForm_nondegenerate (B false).embedding (B true).embedding (chordFlow D 0))
    (hCert₀ : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    (hCert₁ : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (trineSpatialIndexedMap v.map) i) (S.coords i).matrix)
    {γ₀ γ₁ : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hDecay₀ : ExponentialChordAsymptotics D u γ₀) (hDecay₁ : ExponentialChordAsymptotics D v γ₁)
    (a : Bool → TrineProduct) (ha : ∀ (out : Bool) t, (chord out).val t = a out)
    (E : Bool → Fibre ≃L[ℝ] H)
    (hEnd₀ : ∀ (out : Bool) (t : I) (w : Fibre), G₀ (side out, t) w =
      E out (mfderiv I₃ I₃ (chordFlow D (t : ℝ) 0) (a out)
        (trineSpatialCenterFrame u.map T (side out, t) w)))
    (hEnd₁ : ∀ (out : Bool) (t : I) (w : Fibre), G₁ (side out, t) w =
      E out (mfderiv I₃ I₃ (chordFlow D (t : ℝ) 0) (a out)
        (trineSpatialCenterFrame v.map S (side out, t) w)))
    (hG₀c : Continuous fun q ↦ (G₀ q : Fibre →L[ℝ] H))
    (hG₁c : Continuous fun q ↦ (G₁ q : Fibre →L[ℝ] H))
    (hG₀s : ContDiffOn ℝ ∞ (fun z : Pt ↦ (G₀ (stripParameter z.1, chordParameter z.2)).toContinuousLinearMap)
      Floer.closedStrip)
    (hG₁s : ContDiffOn ℝ ∞ (fun z : Pt ↦ (G₁ (stripParameter z.1, chordParameter z.2)).toContinuousLinearMap)
      Floer.closedStrip)
    (hG₀end : ∀ (out j : Bool), ∀ᶠ s in tail out, G₀ (stripParameter s, edge j) = G₀ (side out, edge j))
    (hG₁end : ∀ (out j : Bool), ∀ᶠ s in tail out, G₁ (stripParameter s, edge j) = G₁ (side out, edge j))
    (hG₀ω : ∀ q x y, (inner ℂ (G₀ q x) (G₀ q y)).im = trineSpatialModelSymplecticForm u.map x y)
    (hG₁ω : ∀ q x y, (inner ℂ (G₁ q x) (G₁ q y)).im = trineSpatialModelSymplecticForm v.map x y) :
    ∃ κ > (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ → δ < κ →
      (stripConstantPrincipal (stripEuclideanPrincipal 3) δ PL 4).IsFredholm ∧
        (stripConstantPrincipal (stripEuclideanPrincipal 3) δ QL 4).IsFredholm ∧
        (stripConstantPrincipal (stripEuclideanPrincipal 3) δ PL 4).index -
          (stripConstantPrincipal (stripEuclideanPrincipal 3) δ QL 4).index =
          trineNativeClosedDeterminantMaslov (trineNativeClosedStripDifference u v) := by
  let form := trineSpatialEuclideanForm u.map T D
  have hform := trineSpatialEuclideanForm_apply u.map T D
  have hA₀ω := trineSpatialIndexNativeNormalizedFrame_area_of_model u.map T G₀ form hform hG₀ω
  have hA₁ω := trineSpatialIndexNativeNormalizedFrame_area_of_model v.map S G₁ form hform hG₁ω
  have hP₀ (out : Bool) (t : I) (w : Fibre) : A₀ (side out, t) w =
      E out (mfderiv I₃ I₃ (chordFlow D (t : ℝ) 0) ((chord out).val t) w) := by
    let C := trineSpatialCenterFrame u.map T (side out, t)
    change G₀ (side out, t) (C.symm w) = _
    rw [hEnd₀, ContinuousLinearEquiv.apply_symm_apply, ha out t]
  have hP₁ (out : Bool) (t : I) (w : Fibre) : A₁ (side out, t) w =
      E out (mfderiv I₃ I₃ (chordFlow D (t : ℝ) 0) ((chord out).val t) w) := by
    let C := trineSpatialCenterFrame v.map S (side out, t)
    change G₁ (side out, t) (C.symm w) = _
    rw [hEnd₁, ContinuousLinearEquiv.apply_symm_apply, ha out t]
  obtain ⟨hTrans, κ, hκ, hInv⟩ :=
    exists_trineSpatial_indexLimitPlanes_smallWeight_invertible u T A₀ hND E hP₀ form hform hA₀ω
  have hC₀ : Continuous fun q ↦ (trineMaslovSpatialReadout u.map T A₀ q : Fibre →L[ℝ] H) := by
    simpa only [trineMaslovSpatialReadout_nativeNormalizedFrame] using hG₀c
  have hC₁ : Continuous fun q ↦ (trineMaslovSpatialReadout v.map S A₁ q : Fibre →L[ℝ] H) := by
    simpa only [trineMaslovSpatialReadout_nativeNormalizedFrame] using hG₁c
  have hS₀ : ContDiffOn ℝ ∞ (trineSpatialIndexCylindricalReadout u.map T A₀) Floer.closedStrip := by
    refine hG₀s.congr fun z _ ↦ ?_
    change (trineMaslovSpatialReadout u.map T A₀ (stripParameter z.1, chordParameter z.2)).toContinuousLinearMap = _
    rw [trineMaslovSpatialReadout_nativeNormalizedFrame]
  have hS₁ : ContDiffOn ℝ ∞ (trineSpatialIndexCylindricalReadout v.map S A₁) Floer.closedStrip := by
    refine hG₁s.congr fun z _ ↦ ?_
    change (trineMaslovSpatialReadout v.map S A₁ (stripParameter z.1, chordParameter z.2)).toContinuousLinearMap = _
    rw [trineMaslovSpatialReadout_nativeNormalizedFrame]
  have hE₀ (out j : Bool) : ∀ᶠ s in tail out,
      trineMaslovSpatialReadout u.map T A₀ (stripParameter s, edge j) =
        trineMaslovSpatialReadout u.map T A₀ (side out, edge j) := by
    simpa only [trineMaslovSpatialReadout_nativeNormalizedFrame] using hG₀end out j
  have hE₁ (out j : Bool) : ∀ᶠ s in tail out,
      trineMaslovSpatialReadout v.map S A₁ (stripParameter s, edge j) =
        trineMaslovSpatialReadout v.map S A₁ (side out, edge j) := by
    simpa only [trineMaslovSpatialReadout_nativeNormalizedFrame] using hG₁end out j
  refine ⟨κ, hκ, fun δ hδ hδκ ↦ ?_⟩
  exact trineSpatial_actualPair_normalizedIndexDifference u v T S A₀ A₁ hCert₀ hCert₁
    hγ₀ hγ₁ hDecay₀ hDecay₁ a ha hC₀ hC₁ hS₀ hS₁ hE₀ hE₁
    (fun out t w ↦ (hP₀ out t w).trans (hP₁ out t w).symm)
    form hform hA₀ω hA₁ω hδ hδκ hTrans hInv

end JainFirst.Pairwise.TrineAmbient
