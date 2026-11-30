module

public import JainFirst.Unconditional.Polygon.Centre.SelectedCover
public import JainFirst.Unconditional.Polygon.Centre.SelectedCentre
public import JainFirst.Unconditional.Polygon.Spec.SelectedCoherence
import all JainFirst.Unconditional.Polygon.Spec.SelectedPair

/-!
# Every native polygon of `D⋆ a` is the centre of a selected universal chart

`exists_selectedUniversalChart_at`: at every seed `a` and every native polygon `u` of
`selectedGeometry G φ a` on a normalized stable domain `d₀`, the chart of
`Centre.exists_selectedUniversalChart_centre` (selected pair, height Hamiltonian, roundness,
selected degree, `δ⋆`, frozen ends, `EndModelWeight` at `δ⋆`) is a `SelectedUniversalChart G φ hn X`
centred at `(a, u)`. So the charts quantified in `SelectedUniversalCoverage` exist at every centre;
what the coverage adds is the centre parity (C3) and the neighbourhood coverage.
-/

public noncomputable section

open Filter Function Metric Set Topology TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Centre

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Chart

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label

set_option maxHeartbeats 1600000 in
/-- **The selected universal chart at a native polygon** (C2 and the universal neighbourhood
proved; no centre parity). -/
theorem exists_selectedUniversalChart_at (a : Λ) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Label)
    (d₀ : NormalizedDomain n)
    (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
    (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))
    (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)) :
    ∃ c : SelectedUniversalChart G φ hn X, c.a = a ∧ c.d₀ = d₀ ∧ c.u₀ = u.toFun ∧
      HEq c.x x ∧ HEq c.z z := by
  obtain ⟨A, T, sectionMap, region, hTube, hOpen, -, hRegT, hSmooth, -, hZeros, -, U, hUo, hcU,
    hUsub, hreg⟩ :=
    exists_selectedUniversalChart_centre G φ (selectedPair G φ) (selectedPair_hamiltonian G φ)
      (selectedPair_roundNeighborhoods G φ) (selectedDegree G φ) a hn X d₀ x z u (selectedWeight G φ)
      (selectedWeight_pos G φ) (fun a b t ht ↦ selectedPair_freezeSmooth_ends G φ a b t ht)
      (endModelWeight_selectedWeight G φ)
  exact ⟨⟨a, d₀, u.toFun, u.onSide, A, x, z, T, sectionMap, region, U, hTube, hOpen, hRegT, hSmooth,
    fun b hb param h0 ↦ (hZeros b hb param h0).2, hUo, hcU, hUsub, hreg⟩, rfl, rfl, rfl, HEq.rfl, HEq.rfl⟩

end JainFirst.Unconditional.Polygon.Centre
