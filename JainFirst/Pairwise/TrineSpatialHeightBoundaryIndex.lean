module

public import JainFirst.Pairwise.TrineSpatialHeightCommonWeight
public import JainFirst.Native.StripAnalysis.StripEuclideanMovingBoundaryIndex
public import JainFirst.Native.StripAnalysis.StripUnitaryRealFrames
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame
import all JainFirst.Pairwise.TrineSpatialHeightCommonWeight
import all JainFirst.Pairwise.TrineSpatialMaslovPlaneReadout

/-!
# Uniform boundary index for the actual first-height equations

The selected physical normalized gauge determines the actual weighted
section, its Fredholm derivative, and continuous real frames on both whole
compactified boundaries. The same interval of positive weights works for
the entire native strip family.
-/

public noncomputable section

open Complex Filter Function Manifold Matrix Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface Native.Slice.Block Native.StripAnalysis TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Square" => ChordInterval × ChordInterval
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "R³" => (Fin 3 → ℝ)
local notation "U₃" => Matrix.unitaryGroup (Fin 3) ℂ
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "side" out:max => (ite (out = true) chordStart chordFinish : ChordInterval)
local notation "edge" b:max => (ite (b = true) chordFinish chordStart : ChordInterval)
local notation "tail" d:max => (ite (d = true) (atTop : Filter ℝ) atBot)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "J₀" => triangleProductStructure
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  {u : Strip D input output} {T : StripProductTransport (trineSpatialIndexedMap u.map)}
  {k : Bool → Bool × Bool} (R : TrineSpatialHeightModelReadout u T k)

/-- The selected normalized readout's actual limiting boundary planes. -/
def TrineSpatialHeightModelReadout.endPlanes : Bool → Bool → Submodule ℝ H :=
  trineSpatialIndexNormalizedLimitPlanes u.map T
    (trineSpatialIndexNativeNormalizedFrame u.map T R.frame) (trineMaslovStripSupport u)

/-- Coherent boundary frames and their actual two-end determinant parity. -/
def TrineSpatialHeightBoundaryIndexRealization (index : ℤ) : Prop :=
  ∃ (W : Bool → Bool → U₃) (C : Bool → C(ChordInterval, R³ →L[ℝ] H)),
    (∀ b t, Injective (C b t)) ∧
    (∀ b s, (C b (stripParameter s)).range = R.planes b s) ∧
    (∀ b d, C b (edge d) = stripMatrixRealFrame (W b d : Mat)) ∧
    (Even index ↔
      0 < ((((W false false)⁻¹ * W true false : U₃) : Mat).map Complex.im).det *
          ((((W false true)⁻¹ * W true true : U₃) : Mat).map Complex.im).det)

/-- The genuine normalized model is Fredholm and has coherent boundary-sign
parity at each weight in its physical end interval. -/
theorem TrineSpatialHeightModelReadout.fredholm_boundaryIndex
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    {κ δ : ℝ} (hδ : 0 ≤ δ) (hδκ : δ < κ)
    (hTrans : ∀ out, Disjoint (R.endPlanes out false) (R.endPlanes out true))
    (hInv : ∀ (out : Bool) (η : ℝ), |η| < κ →
      (stripConstantPrincipal (stripEuclideanPrincipal 3) η (fun j _ ↦ R.endPlanes out j) 4).IsInvertible) :
    (stripConstantPrincipal (stripEuclideanPrincipal 3) δ R.planes 4).IsFredholm ∧
      TrineSpatialHeightBoundaryIndexRealization R
        (stripConstantPrincipal (stripEuclideanPrincipal 3) δ R.planes 4).index := by
  let A := trineSpatialIndexNativeNormalizedFrame u.map T R.frame
  let form := trineSpatialEuclideanForm u.map T D
  have hform := trineSpatialEuclideanForm_apply u.map T D
  have hArea := trineSpatialIndexNativeNormalizedFrame_area_of_model u.map T R.frame form hform R.area
  have hSmooth : ContDiffOn ℝ ∞ (trineSpatialIndexCylindricalReadout u.map T A) Floer.closedStrip := by
    refine R.smooth.congr fun z _ ↦ ?_
    change (trineMaslovSpatialReadout u.map T A (stripParameter z.1, chordParameter z.2)).toContinuousLinearMap = _
    rw [trineMaslovSpatialReadout_nativeNormalizedFrame]
  have hEnd (out j : Bool) : ∀ᶠ s in (if out then atBot else atTop : Filter ℝ),
      trineMaslovSpatialReadout u.map T A (stripParameter s, edge j) =
        trineMaslovSpatialReadout u.map T A (side out, edge j) := by
    simpa only [A, trineMaslovSpatialReadout_nativeNormalizedFrame] using R.boundaryPlateau out j
  obtain ⟨hProj,hTail⟩ := trineSpatial_actualNormalizedProjectionData u T A hCert hγ hDecay
    (fun out ↦ globalArcEndPoint (k out).1 (k out).2) ha hSmooth hEnd
  let Q := fun d j ↦ R.endPlanes (!d) j
  have hQLag (d j : Bool) : form.IsLagrangian (Q d j) :=
    trineSpatialIndexNormalizedLimitPlanes_lagrangian u.map T A (trineMaslovStripSupport u)
      form hArea (!d) j
  have hPLag := trineMaslovNormalizedPlanes_lagrangian u.map T A
    (trineMaslovStripSupport u) form hArea
  have hInv₀ (d : Bool) :
      (stripConstantPrincipal (stripEuclideanPrincipal 3) δ (fun j _ ↦ Q d j) 4).IsInvertible :=
    hInv (!d) δ ((abs_of_nonneg hδ).symm ▸ hδκ)
  let M := trineSpatial_euclideanEndModel_of_projectionDecay_and_endInverses (n := 2)
    form hform R.planes Q hPLag hQLag hProj (fun d ↦ hTrans (!d)) γ hγ hTail δ hδ hInv₀
  have hFred := M.fredholm
  obtain ⟨B, U, W, r, N, _, _, hBs, hBi, hNear, hUs, hUP, hWQ, hPlateau, _, hParity⟩ :=
    exists_index_stripEuclidean_of_movingBoundary form hform (trineMaslovStandard_compatible form hform)
      R.planes Q hPLag hQLag hProj (fun d ↦ hTrans (!d)) hγ hTail hδ hδκ
      (fun d ↦ hInv (!d)) hFred
  have hBt (b d : Bool) : Tendsto (fun s : ℝ ↦ B (s, if b then 1 else 0)) (tail d) (𝓝 1) := by
    have hs : Tendsto (fun s : ℝ ↦ |s|) (tail d) atTop := by
      cases d
      · exact tendsto_abs_atBot_atTop
      · exact tendsto_abs_atTop_atTop
    have hρ := (Real.tendsto_exp_atBot.comp
      (hs.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).const_mul N
    rw [mul_zero] at hρ
    apply Metric.tendsto_nhds.mpr
    intro a ha
    filter_upwards [hρ.eventually (Iio_mem_nhds ha)] with s hs
    rw [dist_eq_norm]
    exact (hNear b s).trans_lt hs
  have hUt (b d : Bool) : ∀ᶠ s in tail d, U b s = W b d := by
    cases d
    · exact (eventually_le_atBot (-r)).mono fun s hs ↦ hPlateau b false s hs
    · exact (eventually_ge_atTop r).mono fun s hs ↦ hPlateau b true s hs
  choose C hCi hCP hC₀ hC₁ using fun b ↦
    exists_compactified_stripUnitaryRealFrame_of_gauge (R.planes b) (fun d ↦ Q d b)
      (fun s ↦ B (s, if b then 1 else 0)) (hBs.comp (contDiff_id.prodMk contDiff_const))
      (fun s ↦ hBi _) (hBt b) (U b) (hUs b) (hUP b) (W b) (hWQ b) (hUt b)
  refine ⟨hFred, W, C, hCi, hCP, ?_, hParity⟩
  intro b d
  cases d
  · exact hC₀ b
  · exact hC₁ b

/-- The same genuine normalized gauge realizes the native derivative and its
boundary determinant parity. The Fredholm property is a conclusion. -/
theorem TrineSpatialHeightModelReadout.actualSection_boundaryIndex
    (ε : ℝ) (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    (hRound : ∀ (k : Bool × Bool), ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w = J₀ p w)
    {κ δ : ℝ} (hδ : 0 < δ) (hδκ : δ < κ)
    (hTrans : ∀ out, Disjoint (R.endPlanes out false) (R.endPlanes out true))
    (hInv : ∀ (out : Bool) (η : ℝ), |η| < κ →
      (stripConstantPrincipal (stripEuclideanPrincipal 3) η (fun j _ ↦ R.endPlanes out j) 4).IsInvertible) :
    ∃ index : ℤ, TrineSpatialSectionHasIndex u T δ index ∧
      TrineSpatialHeightBoundaryIndexRealization R index := by
  obtain ⟨hFred,hParity⟩ := R.fredholm_boundaryIndex hCert hγ hDecay ha hδ.le hδκ hTrans hInv
  have hRnd (out : Bool) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
      (w : TangentSpace I₃ (globalArcEndPoint (k out).1 (k out).2)) :
      D.complexStructure.tangentEndomorphism (t, globalArcEndPoint (k out).1 (k out).2) w =
        J₀ (globalArcEndPoint (k out).1 (k out).2) w := by
    obtain ⟨_, _, hp, hJ⟩ := hRound (k out)
    exact hJ t (Ioo_subset_Icc_self ht) _ hp w
  refine ⟨_, ?_, hParity⟩
  rw [R.planes_eq_heightImagePlanes] at hFred ⊢
  exact trineSpatial_heightSection_has_normalizedIndex u T ε hH hCert hγ hDecay
    k ha hRnd R.frame R.smooth R.complex R.plateau hδ hFred

/-- One positive weight interval is chosen before all actual native height
strips. Each strip has a genuine full-state section with a Fredholm derivative
and coherent compactified boundary frames giving its determinant parity. -/
theorem exists_trineSpatial_height_uniform_actualSectionBoundaryIndex
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ (k : Bool × Bool), ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w = J₀ p w) :
    ∃ κ > (0 : ℝ), ∀ (input output : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D input output) (δ : ℝ), 0 < δ → δ < κ →
      ∃ (T : StripProductTransport (trineSpatialIndexedMap u.map))
        (R : TrineSpatialHeightModelReadout u T (trineHeightEndLabels ε hε hπ hH input output))
        (index : ℤ), TrineSpatialSectionHasIndex u T δ index ∧
          TrineSpatialHeightBoundaryIndexRealization R index := by
  obtain ⟨κ,hκ,hInv⟩ := exists_trineSpatial_height_uniformEndGap ε hε hπ hH hRound
  obtain ⟨γ,hγ,hDecay⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  have hg : 0 < γ / 2 := by linarith
  have hg' : γ / 2 < γ := by linarith
  refine ⟨κ, hκ, fun input output u δ hδ hδκ ↦ ?_⟩
  have hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iπ ∞
      (stripMap (trineSpatialIndexedMap u.map)) Floer.closedStrip :=
    contMDiff_toPi.comp_contMDiffOn u.smooth
  obtain ⟨T,hT⟩ := exists_stripProductTransport_certified (trineSpatialIndexedMap u.map) hu
  have hD := hDecay D hH hRound input output u _ hg hg'
  let k := trineHeightEndLabels ε hε hπ hH input output
  have ha := trineHeightEndLabels_apply ε hε hπ hH input output
  obtain ⟨R⟩ := exists_trineSpatial_heightReadout u T ε hH k ha hRound hT hg hD
  obtain ⟨hTr,hI⟩ := hInv input output u T R
  obtain ⟨index,hIndex,hBoundary⟩ := R.actualSection_boundaryIndex ε hH hT hg hD ha hRound hδ hδκ hTr hI
  exact ⟨T,R,index,hIndex,hBoundary⟩

end JainFirst.Pairwise.TrineAmbient
