module

public import JainFirst.Pairwise.TrineSpatialFredholmCenter
public import JainFirst.Pairwise.TrineSpatialHeightFamilyIndex

/-!
# Physical Fredholm centres throughout the compatible first-height family

The endpoint interval is fixed using four stationary reference strips.
It is independent of every later compatible datum, so these centres can
be used in a single universal perturbation family.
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
local notation "Point" => ℝ × ℝ
local notation "J₀" => triangleProductStructure
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- One positive interval is chosen before the compatible datum. Every
actual strip for any locally round datum with the fixed first-height
Hamiltonian has a literal spatial Fredholm centre throughout this interval.
The true background, coefficient domain and certified transport are retained
on the very tube whose derivative is Fredholm. -/
theorem exists_prescribedHeight_family_uniform_fredholmCenter
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
    (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace Iₛ p,
          D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w),
    ∀ δ : ℝ, 0 < δ → δ < κ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), Nonempty (TrineSpatialFredholmCenter u δ) := by
  obtain ⟨κ, hκ, hRelative⟩ :=
    exists_trineSpatial_heightFamily_uniform_nativeRelativeIndex ε hε hπ
  obtain ⟨γ, hγ, hDecay⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  have hg : 0 < γ / 2 := by linarith
  have hg' : γ / 2 < γ := by linarith
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ input output u ↦ ?_⟩
  have hSmooth : ContMDiffOn 𝓘(ℝ, Point) Iπ ∞
      (stripMap (trineSpatialIndexedMap u.map)) Floer.closedStrip :=
    contMDiff_toPi.comp_contMDiffOn u.smooth
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified (trineSpatialIndexedMap u.map) hSmooth
  obtain ⟨n, _, hn, _, _, _⟩ := hRelative D hH hRound δ hδ hδκ input output u u T T hCert hCert
  let labels := trineHeightEndLabels ε hε hπ hH input output
  let ends (out : Bool) := globalArcEndPoint (labels out).1 (labels out).2
  have ha : ∀ (out : Bool) t, (if out then output else input).val t = ends out :=
    trineHeightEndLabels_apply ε hε hπ hH input output
  obtain ⟨background, hJet, hCompact⟩ := exists_trineSpatialJetBackground u T hCert hg
    (hDecay D hH hRound input output u _ hg hg') ends ha
  exact exists_trineSpatialFredholmCenter_of_nativeIndex u T hCert hδ background hJet hCompact hn

end JainFirst.Pairwise.TrineAmbient
