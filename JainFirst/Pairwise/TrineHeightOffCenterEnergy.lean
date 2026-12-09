module

public import JainFirst.Pairwise.TrineSpatialCenteredRegularity
public import JainFirst.Pairwise.TrineHeightIsolatedEnergy
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.Strip

/-! From selected geometric regularity to the isolated-energy hypotheses. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 TrineReindex

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Point" => (ℝ × ℝ)
local notation "J₀" => triangleProductStructure

variable {D : StripData trineProductForm}

/-- On one interval chosen before the strips, actual off-center regularity
witnesses give regularity of the same certified centered operators used in
the relative-index and isolated-energy comparisons. -/
theorem exists_prescribedHeight_uniform_isolatedRegularity_of_offCenter
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace Iₛ p,
          D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w) :
    ∃ κ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output) (hu : u.Nonstationary),
        IsOpen ({stripPoint D input output ⟨u, hu⟩} : Set (Floer.StripModuli input output)) →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      TrineHeightIsolatedRegularity (D := D) δ := by
  obtain ⟨κ, hκ, hRelative⟩ :=
    exists_trineSpatial_height_uniform_nativeRelativeIndex ε hε hπ hH hRound
  refine ⟨κ, hκ, fun δ hδ hδκ hSelected input output u hu hIso ↦ ?_⟩
  obtain ⟨r⟩ := hSelected input output u hu hIso
  have hSmooth : ContMDiffOn 𝓘(ℝ, Point) Iπ ∞
      (stripMap (trineSpatialIndexedMap u.map)) Floer.closedStrip :=
    contMDiff_toPi.comp_contMDiffOn u.smooth
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified (trineSpatialIndexedMap u.map) hSmooth
  obtain ⟨m, _, hm, _, _, _⟩ := hRelative δ hδ hδκ input output u u T T hCert hCert
  exact ⟨T, hCert, r.regularity_of_nativeIndex T hδ.le hm⟩

end JainFirst.Pairwise.TrineAmbient
