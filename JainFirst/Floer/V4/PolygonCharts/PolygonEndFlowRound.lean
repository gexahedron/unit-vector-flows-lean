module

public import JainFirst.Floer.V4.PolygonCharts.PolygonEndFlowTails
public import JainFirst.Floer.V4.PairExistence.ChordFlowTailCR

/-! The actual selected height-pair equation on a positive polygon tail. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {D O : Type} [Fintype D]

local notation "Iₛ" => sphereProductModel D
local notation "Mₛ" => (D → UnitSphere)
local notation "σ" => sphereProductForm D
local notation "J₀" => potentialProductStructure D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

variable {L : O → Set (D → UnitSphere)}
  (A : FloerGeometry (form := sphereProductForm D) L) (hA : A.MatchesEnds)
  {n : ℕ} (X : Fin (n + 1) → O) (d : PolygonDomain n)
  {labels : Fin (n + 1) → Set (D → UnitSphere)}
  {ends : Fin (n + 1) → C(ChordInterval, D → UnitSphere)}
  (u : Polygon (A.polygonData n X d) labels ends) (i : Fin (n + 1))

local notation "B" => A.stripDataAtEnd X i
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (A.polygonData n X d) i)
local notation "v" => chordFlowRawEnd B (u.toFun ∘ e)

include hA

/-- The original selected structure is round on an open neighbourhood of the
prescribed chord graph. The actual polygon tail consequently satisfies the
round equation, including both original boundary sides. -/
theorem eventually_polygonEndFlow_round_cr_closed (hi : i ≠ 0) (a : D → Vec3)
    (hB : chordVectorField B = fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight a))
    {U : Set (ℝ × Mₛ)} (hU : IsOpen U)
    (hg : ∀ t : ChordInterval, (t.val, ends i t) ∈ U)
    (hJ : ∀ p ∈ U, (A.stripDataAtEnd X i).complexStructure.tangentEndomorphism p =
      (J₀).toEndomorphism p.2) :
    ∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
      mfderivWithin P Iₛ v S (s, t) (0, 1) =
        (J₀) (v (s, t)) (mfderivWithin P Iₛ v S (s, t) (1, 0)) := by
  apply eventually_polygonEndFlow_cr_closed A (hσ).isNondegenerate X d u i hA hi J₀
  have hlim : TendstoUniformlyOn
      (fun s (t : ChordInterval) ↦ (u.toFun ∘ e) (s, t)) (ends i) atTop univ := by
    simpa [endFilter, hi, Function.comp_apply] using u.asymptotic i
  filter_upwards [eventually_endGraph_mem_of_uniformLimit (ends i) hlim hU hg] with s hs t ht w
  apply chordFlowPulledStructure_eq_round_at_height B a hB t (v (s, t)) ?_ w
  have hmem : (t, chordFlow B 0 t (v (s, t))) ∈ U := by
    rw [chordFlowRawEnd_recover B (hσ).isNondegenerate (u.toFun ∘ e) (s, t)]
    exact hs t ht
  exact hJ _ hmem

end JainFirst.Floer.V4
