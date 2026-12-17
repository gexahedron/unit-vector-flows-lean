module

public import JainFirst.Pairwise.TrineSpatialHeightCommonWeight
import all JainFirst.Pairwise.TrineSpatialIndexHeightNativePair
import all JainFirst.Pairwise.TrineSpatialMaslovPlaneReadout
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm

/-!
# One weight interval for the actual relative integer index

The end inverse interval depends only on the four physical chords. The
relative index theorem can therefore use one interval chosen before both
strips and before their certified transports. This allows its comparison
at the same fixed weight at which the actual perturbation family is made
regular.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface Native.Slice.Block Native.StripAnalysis TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Q" => ChordInterval × ChordInterval
local notation "Pt" => ℝ × ℝ
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "edge" j:max => (ite (j = true) chordFinish chordStart : ChordInterval)
local notation "side" out:max => (ite (out = true) chordStart chordFinish : ChordInterval)
local notation "tail" out:max => (ite (out = true) (atBot : Filter ℝ) atTop)
local notation "J₀" => triangleProductStructure
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}

/-- A single interval, chosen before any strips or transports, gives the
exact relative integer index of the actual spatial derivatives. -/
theorem exists_trineSpatial_height_uniform_nativeRelativeIndex
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w) :
    ∃ κ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < κ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u v : Strip D input output)
        (T : StripProductTransport (trineSpatialIndexedMap u.map))
        (S : StripProductTransport (trineSpatialIndexedMap v.map)),
      (∀ i, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) →
      (∀ i, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap v.map) i) (S.coords i).matrix) →
      ∃ (m n : ℤ), TrineSpatialSectionHasIndex u T δ m ∧ TrineSpatialSectionHasIndex v S δ n ∧
        m - n = trineNativeClosedDeterminantMaslov (trineNativeClosedStripDifference u v) ∧
        u.energy - v.energy = Real.pi * ((m - n : ℤ) : ℝ) := by
  obtain ⟨κ, hκ, hInv⟩ := exists_trineSpatial_height_uniformEndGap ε hε hπ hH hRound
  obtain ⟨γ, hγ, hDecay⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  have hg : 0 < γ / 2 := by linarith
  have hg' : γ / 2 < γ := by linarith
  refine ⟨κ, hκ, fun δ hδ hδκ input output u v T S hCert₀ hCert₁ ↦ ?_⟩
  have hDecay₀ := hDecay D hH hRound input output u _ hg hg'
  have hDecay₁ := hDecay D hH hRound input output v _ hg hg'
  let k := trineHeightEndLabels ε hε hπ hH input output
  have ha := trineHeightEndLabels_apply ε hε hπ hH input output
  obtain ⟨R₀⟩ := exists_trineSpatial_heightReadout u T ε hH k ha hRound hCert₀ hg hDecay₀
  obtain ⟨R₁⟩ := exists_trineSpatial_heightReadout v S ε hH k ha hRound hCert₁ hg hDecay₁
  obtain ⟨hTrans, hEndInv⟩ := hInv input output u T R₀
  let A₀ := trineSpatialIndexNativeNormalizedFrame u.map T R₀.frame
  let A₁ := trineSpatialIndexNativeNormalizedFrame v.map S R₁.frame
  let form := trineSpatialEuclideanForm u.map T D
  have hform := trineSpatialEuclideanForm_apply u.map T D
  have hA₀ω := trineSpatialIndexNativeNormalizedFrame_area_of_model
    u.map T R₀.frame form hform R₀.area
  have hA₁ω := trineSpatialIndexNativeNormalizedFrame_area_of_model
    v.map S R₁.frame form hform R₁.area
  have hC₀ : Continuous fun q ↦ (trineMaslovSpatialReadout u.map T A₀ q : Fibre →L[ℝ] H) := by
    simpa only [A₀, trineMaslovSpatialReadout_nativeNormalizedFrame] using R₀.continuous
  have hC₁ : Continuous fun q ↦ (trineMaslovSpatialReadout v.map S A₁ q : Fibre →L[ℝ] H) := by
    simpa only [A₁, trineMaslovSpatialReadout_nativeNormalizedFrame] using R₁.continuous
  have hS₀ : ContDiffOn ℝ ∞ (trineSpatialIndexCylindricalReadout u.map T A₀) Floer.closedStrip := by
    refine R₀.smooth.congr fun z _ ↦ ?_
    change (trineMaslovSpatialReadout u.map T A₀ (stripParameter z.1, chordParameter z.2)).toContinuousLinearMap = _
    rw [trineMaslovSpatialReadout_nativeNormalizedFrame]
  have hS₁ : ContDiffOn ℝ ∞ (trineSpatialIndexCylindricalReadout v.map S A₁) Floer.closedStrip := by
    refine R₁.smooth.congr fun z _ ↦ ?_
    change (trineMaslovSpatialReadout v.map S A₁ (stripParameter z.1, chordParameter z.2)).toContinuousLinearMap = _
    rw [trineMaslovSpatialReadout_nativeNormalizedFrame]
  have hE₀ (out j : Bool) : ∀ᶠ s in tail out,
      trineMaslovSpatialReadout u.map T A₀ (stripParameter s, edge j) =
        trineMaslovSpatialReadout u.map T A₀ (side out, edge j) := by
    simpa only [A₀, trineMaslovSpatialReadout_nativeNormalizedFrame] using R₀.boundaryPlateau out j
  have hE₁ (out j : Bool) : ∀ᶠ s in tail out,
      trineMaslovSpatialReadout v.map S A₁ (stripParameter s, edge j) =
        trineMaslovSpatialReadout v.map S A₁ (side out, edge j) := by
    simpa only [A₁, trineMaslovSpatialReadout_nativeNormalizedFrame] using R₁.boundaryPlateau out j
  have hCommon (out : Bool) (t : I) (w : Fibre) : A₀ (side out, t) w = A₁ (side out, t) w := by
    change trineSpatialIndexNativeNormalizedFrame u.map T R₀.frame (side out, t) w =
      trineSpatialIndexNativeNormalizedFrame v.map S R₁.frame (side out, t) w
    rw [R₀.native_endFormula, R₁.native_endFormula]
  have hPair := trineSpatial_actualPair_normalizedIndexDifference u v T S A₀ A₁
    hCert₀ hCert₁ hg hg hDecay₀ hDecay₁
    (fun out ↦ globalArcEndPoint (k out).1 (k out).2) ha
    hC₀ hC₁ hS₀ hS₁ hE₀ hE₁ hCommon form hform hA₀ω hA₁ω
    hδ.le hδκ hTrans hEndInv
  change (stripConstantPrincipal (stripEuclideanPrincipal 3) δ R₀.planes 4).IsFredholm ∧
      (stripConstantPrincipal (stripEuclideanPrincipal 3) δ R₁.planes 4).IsFredholm ∧
      (stripConstantPrincipal (stripEuclideanPrincipal 3) δ R₀.planes 4).index -
        (stripConstantPrincipal (stripEuclideanPrincipal 3) δ R₁.planes 4).index =
        trineNativeClosedDeterminantMaslov (trineNativeClosedStripDifference u v) at hPair
  rw [R₀.planes_eq_heightImagePlanes, R₁.planes_eq_heightImagePlanes] at hPair
  have hRnd (out : Bool) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
      (w : TangentSpace I₃ (globalArcEndPoint (k out).1 (k out).2)) :
      D.complexStructure.tangentEndomorphism (t, globalArcEndPoint (k out).1 (k out).2) w =
        J₀ (globalArcEndPoint (k out).1 (k out).2) w := by
    obtain ⟨_, _, hp, hJ⟩ := hRound (k out)
    exact hJ t (Ioo_subset_Icc_self ht) _ hp w
  have hEnergy := trineStrip_energy_sub_eq_pi_mul_closedDeterminantMaslov u v (ha true) (ha false)
  rw [← hPair.2.2] at hEnergy
  exact ⟨_, _, trineSpatial_heightSection_has_normalizedIndex u T ε hH hCert₀ hg hDecay₀
      k ha hRnd R₀.frame R₀.smooth R₀.complex R₀.plateau hδ hPair.1,
    trineSpatial_heightSection_has_normalizedIndex v S ε hH hCert₁ hg hDecay₁
      k ha hRnd R₁.frame R₁.smooth R₁.complex R₁.plateau hδ hPair.2.1, hPair.2.2, hEnergy⟩

end JainFirst.Pairwise.TrineAmbient
