module

public import JainFirst.Pairwise.TrineSpatialDerivativeUniqueness
public import JainFirst.Pairwise.TrineSpatialUniformRelativeIndex
import all JainFirst.Pairwise.TrineSpatialSection
import all JainFirst.Floer.Strip
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Actual Fredholm centres with their coefficient domain retained

The native index theorem supplies Fredholmness of the physical weighted
operator. Reconstructing its spatial tube retains the finite-feature
domain needed by the literal Hilbert family. Equality of the actual
spatial derivatives transfers Fredholmness to this same tube.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 160000

local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "Jets" => TrineSpatialJetFeatures
local notation "J₀" => triangleProductStructure
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}

/-- A physical centered tube, a true jet background, its coefficient
domain, and Fredholmness of the derivative of that exact section. -/
structure TrineSpatialFredholmCenter (u : Strip D input output) (δ : ℝ) where
  transport : StripProductTransport (trineSpatialIndexedMap u.map)
  certified : ∀ i, SphereStripCertifiedTails
    (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (transport.coords i).matrix
  background : Point →ᵇ Jets
  background_jet : ∀ z ∈ Floer.closedStrip,
    background z = trineSpatialResidualJetAt u.map transport z
  tube : SpatialStripTube Iₛ (M := TrineProduct) δ
    (trineSpatialPlanes u.map transport (trineSpatialStripEdges u))
  tube_literal : tube.compactTube = trineSpatialCompactTube u.map transport
  tube_center : tube.map 0 = u.map
  features : Set Jets
  features_open : IsOpen features
  background_mem : background ∈ boundedCompositionDomain features
  domain : features ×ˢ ball (0 : Fibre) tube.radius ⊆
    trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain u.map
  derivative_fredholm :
    (tube.spatialLinearization background features features_open
      (trineSpatialResidualPrincipal u.map D) (trineSpatialResidualZeroth u.map D)
      ((contDiffOn_trineSpatialResidualPrincipal u.map D).mono domain)
      ((contDiffOn_trineSpatialResidualZeroth u.map D).mono domain)).IsFredholm

/-- The native index witness and true jet background yield a literal
Fredholm centre whose coefficient domain is retained. The auxiliary
realization used by the index theorem is compared as an actual operator. -/
theorem exists_trineSpatialFredholmCenter_of_nativeIndex
    (u : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    {δ : ℝ} (hδ : 0 < δ) (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ Floer.closedStrip, background z = trineSpatialResidualJetAt u.map T z)
    (hCompact : closure (range background) ⊆ Prod.fst ⁻¹' range (trineSpatialFeatures u.map T))
    {n : ℤ} (hIndex : TrineSpatialSectionHasIndex u T δ n) :
    Nonempty (TrineSpatialFredholmCenter u δ) := by
  obtain ⟨U₀, r, hU₀, hr, hRange, hProduct⟩ := exists_trineSpatialResidualDomain u.map T
  obtain ⟨S, hRad, hTube, hmap, _hEnd, _hPlanes, _hNorm⟩ :=
    exists_trineSpatialStripTube u T δ hδ.le r hr
  let U : Set Jets := Prod.fst ⁻¹' U₀
  have hU : IsOpen U := hU₀.preimage continuous_fst
  have hB : background ∈ boundedCompositionDomain U := fun _ h ↦ hRange (hCompact h)
  have hDomain : U ×ˢ ball (0 : Fibre) S.radius ⊆
      trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain u.map :=
    fun _ h ↦ hProduct ⟨h.1, ball_subset_ball hRad h.2⟩
  have hG := (contDiffOn_trineSpatialResidualPrincipal u.map D).mono hDomain
  have hF := (contDiffOn_trineSpatialResidualZeroth u.map D).mono hDomain
  obtain ⟨b, R, V, hV, hG', hF', hbJet, hb, _hTube', _hmap', _hEnd',
      _hRealized, _hDerivative, hFred, _hIndex⟩ := hIndex
  have hSame := trineSpatialLinearization_eq u T S R background b U V hU hV
    hG hF hG' hF' hB hb hJet hbJet
  exact ⟨⟨T, hCert, background, hJet, S, hTube, hmap, U, hU, hB, hDomain,
    hSame.symm ▸ hFred⟩⟩

/-- For a fixed locally round first-height datum, one positive interval
works before every actual strip is chosen. All centered geometry and the
Fredholm derivative are constructed from the existing native asymptotic
and index theorems. The interval is allowed to depend on this datum. -/
theorem exists_prescribedHeight_uniform_fredholmCenter
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace Iₛ p,
          D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w) :
    ∃ κ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < κ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), Nonempty (TrineSpatialFredholmCenter u δ) := by
  obtain ⟨κ, hκ, hRelative⟩ :=
    exists_trineSpatial_height_uniform_nativeRelativeIndex ε hε hπ hH hRound
  obtain ⟨γ, hγ, hDecay⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  have hg : 0 < γ / 2 := by linarith
  have hg' : γ / 2 < γ := by linarith
  refine ⟨κ, hκ, fun δ hδ hδκ input output u ↦ ?_⟩
  have hSmooth : ContMDiffOn 𝓘(ℝ, Point) Iπ ∞
      (stripMap (trineSpatialIndexedMap u.map)) Floer.closedStrip :=
    contMDiff_toPi.comp_contMDiffOn u.smooth
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified (trineSpatialIndexedMap u.map) hSmooth
  obtain ⟨n, _, hn, _, _, _⟩ := hRelative δ hδ hδκ input output u u T T hCert hCert
  let labels := trineHeightEndLabels ε hε hπ hH input output
  let ends (out : Bool) := globalArcEndPoint (labels out).1 (labels out).2
  have ha : ∀ (out : Bool) t, (if out then output else input).val t = ends out :=
    trineHeightEndLabels_apply ε hε hπ hH input output
  obtain ⟨background, hJet, hCompact⟩ := exists_trineSpatialJetBackground u T hCert hg
    (hDecay D hH hRound input output u _ hg hg') ends ha
  exact exists_trineSpatialFredholmCenter_of_nativeIndex u T hCert hδ background hJet hCompact hn

end JainFirst.Pairwise.TrineAmbient
