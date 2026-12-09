module

public import JainFirst.Pairwise.TrineSpatialIndexModelGaugePair
public import JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
public import JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
public import JainFirst.Pairwise.TrineSpatialSectionHeightGauge
public import JainFirst.Pairwise.TrineHeightStationaryPlanes
public import JainFirst.Pairwise.TrineHeightDecay
public import JainFirst.Floer.StripParameterTopology
import all JainFirst.Pairwise.TrineSpatialMaslovPlaneReadout
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm

/-!
# The native weighted relative integer for the selected direct height datum

The explicit first-sphere height provides the four literal chords and native
nondegeneracy. The chosen compatible structure is allowed to vary away from
the round neighbourhoods of those chords. The two genuine selected gauges
are returned together with their exact normalized relative index so that
the weighted native derivative comparison uses these same witnesses.
-/

public noncomputable section

open Complex Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface Native.Slice.Block Native.StripAnalysis TrineReindex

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
local notation "endPoint" k:max out:max => (globalArcEndPoint (k out).1 (k out).2)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "J₀" => triangleProductStructure
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}

/-- A chosen physical model gauge together with exactly the facts needed for
the native weighted derivative and the normalized relative index. -/
structure TrineSpatialHeightModelReadout (u : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map)) (k : Bool → Bool × Bool) where
  frame : Q → Fibre ≃L[ℝ] H
  continuous : Continuous (fun q ↦ (frame q).toContinuousLinearMap)
  smooth : ContDiffOn ℝ ∞
    (fun z : Pt ↦ (frame (stripParameter z.1, chordParameter z.2)).toContinuousLinearMap) Floer.closedStrip
  complex : ∀ q v, frame q (trineSpatialCompactPrincipal u.map T D q v) = Complex.I • frame q v
  area : ∀ q v w, (inner ℂ (frame q v) (frame q w)).im = trineSpatialModelSymplecticForm u.map v w
  endFormula : ∀ (out : Bool) (t : I) (v : Fibre),
    frame (side out, t) v = trineSpatialRoundPointCoordinates (endPoint k out)
      (mfderiv I₃ I₃ (chordFlow D (t : ℝ) 0) (endPoint k out)
        (trineSpatialCenterFrame u.map T (side out, t) v))
  plateau : ∀ (out : Bool), ∀ᶠ s in tail out, ∀ t ∈ Icc (0 : ℝ) 1,
    frame (stripParameter s, chordParameter t) =
      trineSpatialHeightGaugeEnd D u.map T (endPoint k out) out t

/-- The selected normalized planes in the exact completed weighted model. -/
def TrineSpatialHeightModelReadout.planes {u : Strip D input output}
    {T : StripProductTransport (trineSpatialIndexedMap u.map)} {k : Bool → Bool × Bool}
    (R : TrineSpatialHeightModelReadout u T k) : Bool → ℝ → Submodule ℝ H :=
  trineMaslovNormalizedPlanes u.map T (trineSpatialIndexNativeNormalizedFrame u.map T R.frame)
    (trineMaslovStripSupport u)

/-- A fixed model plateau really equals the compact readout at the same
boundary endpoint, by continuity and the literal strip-end limit. -/
theorem TrineSpatialHeightModelReadout.boundaryPlateau {u : Strip D input output}
    {T : StripProductTransport (trineSpatialIndexedMap u.map)} {k : Bool → Bool × Bool}
    (R : TrineSpatialHeightModelReadout u T k) (out j : Bool) :
    ∀ᶠ s in tail out, R.frame (stripParameter s, edge j) = R.frame (side out, edge j) := by
  let t : I := edge j
  let W := trineSpatialHeightGaugeEnd D u.map T (endPoint k out) out (t : ℝ)
  have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  have he : ∀ᶠ s in tail out, R.frame (stripParameter s, t) = W := by
    filter_upwards [R.plateau out] with s hs
    have hh := hs (t : ℝ) t.property
    rwa [ht] at hh
  have hp : Tendsto stripParameter (tail out) (𝓝 (side out)) := by
    cases out
    · exact stripParameter_tendsto_atTop
    · exact stripParameter_tendsto_atBot
  have htend : Tendsto (fun s ↦ (R.frame (stripParameter s, t)).toContinuousLinearMap) (tail out)
      (𝓝 (R.frame (side out, t)).toContinuousLinearMap) :=
    (R.continuous.continuousAt (x := (side out, t))).tendsto.comp
      (hp.prodMk_nhds tendsto_const_nhds)
  have hW : Tendsto (fun s ↦ (R.frame (stripParameter s, t)).toContinuousLinearMap) (tail out)
      (𝓝 W.toContinuousLinearMap) :=
    tendsto_const_nhds.congr' (he.mono fun _ h ↦ congrArg ContinuousLinearEquiv.toContinuousLinearMap h.symm)
  have hEq : R.frame (side out, t) = W := by
    have : (tail out).NeBot := by
      cases out
      · change (atTop : Filter ℝ).NeBot
        infer_instance
      · change (atBot : Filter ℝ).NeBot
        infer_instance
    have h := tendsto_nhds_unique htend hW
    apply DFunLike.ext
    intro x
    exact DFunLike.congr_fun h x
  exact he.mono fun _ h ↦ h.trans hEq.symm

/-- For the direct first-sphere height data, both normalized operators are
actually Fredholm for every weight in the selected common interval, and
their index difference is the exact native closed Maslov integer. -/
theorem exists_trineSpatial_heightPairModelIndex
    (u v : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (S : StripProductTransport (trineSpatialIndexedMap v.map))
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ (k : Bool × Bool), ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
    (hCert₀ : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    (hCert₁ : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (trineSpatialIndexedMap v.map) i) (S.coords i).matrix)
    {γ₀ γ₁ : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hDecay₀ : ExponentialChordAsymptotics D u γ₀) (hDecay₁ : ExponentialChordAsymptotics D v γ₁) :
    ∃ (k : Bool → Bool × Bool)
      (_ : ∀ (out : Bool) t, (if out then output else input).val t = endPoint k out)
      (R₀ : TrineSpatialHeightModelReadout u T k) (R₁ : TrineSpatialHeightModelReadout v S k)
      (κ : ℝ), 0 < κ ∧ ∀ δ : ℝ, 0 ≤ δ → δ < κ →
      (stripConstantPrincipal (stripEuclideanPrincipal 3) δ R₀.planes 4).IsFredholm ∧
        (stripConstantPrincipal (stripEuclideanPrincipal 3) δ R₁.planes 4).IsFredholm ∧
        (stripConstantPrincipal (stripEuclideanPrincipal 3) δ R₀.planes 4).index -
          (stripConstantPrincipal (stripEuclideanPrincipal 3) δ R₁.planes 4).index =
          trineNativeClosedDeterminantMaslov (trineNativeClosedStripDifference u v) := by
  let e := prescribedHeightChordEquiv D ε hH hε hπ
  let g (out : Bool) := if out then output else input
  let k (out : Bool) := e.symm (g out)
  have ha (out : Bool) (t : I) : (g out).val t = endPoint k out := by
    have h := congrArg (fun c : HamiltonianChord D globalTrine globalEquators ↦ c.val t)
      (e.apply_symm_apply (g out))
    change (prescribedHeightChord D ε hH (k out).1 (k out).2).val t = (g out).val t at h
    simpa only [prescribedHeightChord_apply] using h.symm
  obtain ⟨G₀, hG₀c, hG₀s, hG₀i, hG₀ω, hE₀, hT₀⟩ :=
    exists_trineSpatial_heightNormalizedGauge u T ε hH hCert₀ hγ₀ hDecay₀ k ha hRound
  obtain ⟨G₁, hG₁c, hG₁s, hG₁i, hG₁ω, hE₁, hT₁⟩ :=
    exists_trineSpatial_heightNormalizedGauge v S ε hH hCert₁ hγ₁ hDecay₁ k ha hRound
  let R₀ : TrineSpatialHeightModelReadout u T k := ⟨G₀, hG₀c, hG₀s, hG₀i, hG₀ω, hE₀, hT₀⟩
  let R₁ : TrineSpatialHeightModelReadout v S k := ⟨G₁, hG₁c, hG₁s, hG₁i, hG₁ω, hE₁, hT₁⟩
  obtain ⟨κ, hκ, hI⟩ := exists_trineSpatial_actualPair_indexDifference_of_modelGauge u v T S G₀ G₁
    (prescribedHeight_nativeNondegenerate D ε hH hε hπ) hCert₀ hCert₁ hγ₀ hγ₁ hDecay₀ hDecay₁
    (fun out ↦ endPoint k out) ha (fun out ↦ trineSpatialRoundPointCoordinates (endPoint k out))
    hE₀ hE₁ hG₀c hG₁c hG₀s hG₁s R₀.boundaryPlateau R₁.boundaryPlateau hG₀ω hG₁ω
  exact ⟨k, ha, R₀, R₁, κ, hκ, hI⟩

/-- The analytic normalized plane fields are exactly the plane fields
of the native weighted derivative change of coordinates. -/
theorem TrineSpatialHeightModelReadout.planes_eq_heightImagePlanes
    {u : Strip D input output} {T : StripProductTransport (trineSpatialIndexedMap u.map)}
    {k : Bool → Bool × Bool} (R : TrineSpatialHeightModelReadout u T k) :
    R.planes = trineSpatialHeightImagePlanes u T R.frame := by
  funext b s
  unfold TrineSpatialHeightModelReadout.planes trineMaslovNormalizedPlanes trineSpatialHeightImagePlanes
  rw [trineMaslovSpatialReadout_nativeNormalizedFrame]

/-- At every sufficiently small common positive weight the two genuine
native section derivatives have their actual Fredholm indices, and the
difference is the Maslov evaluation of the literal closed signed class.
The same integer gives the exact difference of native strip energies. -/
theorem exists_trineSpatial_heightPair_nativeRelativeIndex_of_certifiedTransports
    (u v : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (S : StripProductTransport (trineSpatialIndexedMap v.map))
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ (k : Bool × Bool), ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
    (hCert₀ : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    (hCert₁ : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (trineSpatialIndexedMap v.map) i) (S.coords i).matrix)
    {γ₀ γ₁ : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hDecay₀ : ExponentialChordAsymptotics D u γ₀) (hDecay₁ : ExponentialChordAsymptotics D v γ₁) :
    ∃ κ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < κ →
      ∃ (m n : ℤ), TrineSpatialSectionHasIndex u T δ m ∧ TrineSpatialSectionHasIndex v S δ n ∧
        m - n = trineNativeClosedDeterminantMaslov (trineNativeClosedStripDifference u v) ∧
        u.energy - v.energy = Real.pi * ((m - n : ℤ) : ℝ) := by
  obtain ⟨k, ha, R₀, R₁, κ, hκ, hIndex⟩ :=
    exists_trineSpatial_heightPairModelIndex u v T S ε hε hπ hH hRound hCert₀ hCert₁ hγ₀ hγ₁ hDecay₀ hDecay₁
  have hRnd (out : Bool) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
      (w : TangentSpace I₃ (globalArcEndPoint (k out).1 (k out).2)) :
      D.complexStructure.tangentEndomorphism (t, globalArcEndPoint (k out).1 (k out).2) w =
        J₀ (globalArcEndPoint (k out).1 (k out).2) w := by
    obtain ⟨_, _, hp, hJ⟩ := hRound (k out)
    exact hJ t (Ioo_subset_Icc_self ht) _ hp w
  refine ⟨κ, hκ, fun δ hδ hδκ ↦ ?_⟩
  have h := hIndex δ hδ.le hδκ
  rw [R₀.planes_eq_heightImagePlanes, R₁.planes_eq_heightImagePlanes] at h
  have he := trineStrip_energy_sub_eq_pi_mul_closedDeterminantMaslov u v (ha true) (ha false)
  rw [← h.2.2] at he
  exact ⟨_, _, trineSpatial_heightSection_has_normalizedIndex u T ε hH hCert₀ hγ₀ hDecay₀
      k ha hRnd R₀.frame R₀.smooth R₀.complex R₀.plateau hδ h.1,
    trineSpatial_heightSection_has_normalizedIndex v S ε hH hCert₁ hγ₁ hDecay₁
      k ha hRnd R₁.frame R₁.smooth R₁.complex R₁.plateau hδ h.2.1, h.2.2, he⟩

/-- The selected direct-height compatible datum supplies the transports and
exponential rates itself. The conclusion concerns all actual native strips
with the same ordered ends, in particular the same-circle pairs. -/
theorem exists_trineSpatial_heightPair_nativeRelativeIndex
    (u v : Strip D input output)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ (k : Bool × Bool), ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w) :
    ∃ (T : StripProductTransport (trineSpatialIndexedMap u.map))
      (S : StripProductTransport (trineSpatialIndexedMap v.map)) (κ : ℝ),
      0 < κ ∧ ∀ δ : ℝ, 0 < δ → δ < κ →
        ∃ (m n : ℤ), TrineSpatialSectionHasIndex u T δ m ∧ TrineSpatialSectionHasIndex v S δ n ∧
          m - n = trineNativeClosedDeterminantMaslov (trineNativeClosedStripDifference u v) ∧
          u.energy - v.energy = Real.pi * ((m - n : ℤ) : ℝ) := by
  have hSmooth (w : Strip D input output) :
      ContMDiffOn 𝓘(ℝ, Pt) Iπ ∞ (stripMap (trineSpatialIndexedMap w.map)) Floer.closedStrip :=
    contMDiff_toPi.comp_contMDiffOn w.smooth
  obtain ⟨T, hT⟩ := exists_stripProductTransport_certified (trineSpatialIndexedMap u.map) (hSmooth u)
  obtain ⟨S, hS⟩ := exists_stripProductTransport_certified (trineSpatialIndexedMap v.map) (hSmooth v)
  obtain ⟨γ, hγ, hDecay⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  have hg : 0 < γ / 2 := by linarith
  have hg' : γ / 2 < γ := by linarith
  obtain ⟨κ, hκ, hI⟩ := exists_trineSpatial_heightPair_nativeRelativeIndex_of_certifiedTransports
    u v T S ε hε hπ hH hRound hT hS hg hg
    (hDecay D hH hRound input output u _ hg hg') (hDecay D hH hRound input output v _ hg hg')
  exact ⟨T, S, κ, hκ, hI⟩

end JainFirst.Pairwise.TrineAmbient
