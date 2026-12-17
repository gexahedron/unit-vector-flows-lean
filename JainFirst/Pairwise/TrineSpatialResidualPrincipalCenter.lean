module

public import JainFirst.Pairwise.TrineSpatialResidualIdentification
public import JainFirst.Pairwise.TrineSpatialCompatiblePrincipal
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule

/-!
# The derivative's principal coefficient uses the literal center frame

The original weighted section and the pointwise compatible principal family
agree in the actual native spatial model. The latter is not a replacement
coefficient used only for the index.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))

/-- The actual zeroth-displacement principal coefficient of the nonlinear
section is the exact compactified principal family in the native chart. -/
theorem trineSpatialResidualPrincipal_at_center (w : Point) (hw : w ∈ Floer.closedStrip) (v : Fibre) :
    trineSpatialResidualPrincipal u.map D (trineSpatialResidualJetAt u.map T w, 0) v =
      trineSpatialCompactPrincipal u.map T D (stripParameter w.1, chordParameter w.2) v := by
  let q := (stripParameter w.1, chordParameter w.2)
  obtain ⟨U, r, _, hr, hR, hD⟩ := exists_trineSpatialResidualDomain u.map T
  have hdom : (trineSpatialResidualFeatureMap u.map T w, 0) ∈ trineSpatialResidualDomain u.map :=
    hD ⟨hR (mem_range_self q), mem_ball_self hr⟩
  obtain ⟨S, _, hTube, _, _, _, _⟩ := exists_trineSpatialStripTube u T 0 le_rfl 1 zero_lt_one
  have hb : (0 : Fibre) ∈ ball 0 S.radius := mem_ball_self S.radius_pos
  rw [trineSpatialResidualPrincipal_eq_pair u T S hTube w hw 0 hb hdom,
    trineSpatialCompactPrincipal_apply]
  simp only [SpatialStripTube.pairPrincipalInFrame, dite_eq_left hb]
  let e := S.tube_frame w 0 hb
  let A := trineSpatialCenterFrame u.map T q
  have he (v : Fibre) : (e.symm v : Fibre) = A v := by
    have hmap : (fun a : Fibre ↦ S.tube (w, a)) =
        fun a : Fibre ↦ trineSpatialCompactTube u.map T (q, a) := by
      funext a
      rw [← S.compactTube_pullback, hTube]
    rw [show (e.symm v : Fibre) = mfderiv 𝓘(ℝ, Fibre) I₃ (fun a ↦ S.tube (w, a)) 0 v from
      S.tube_frame_symm w 0 hb v, hmap]
    exact trineSpatialCompactTube_mfderiv_zero u.map T q v
  have hY : S.tube (w, 0) = u.map q := by
    rw [← S.compactTube_pullback, hTube]
    exact trineSpatialCompactTube_zero u.map T q
  have ht : (q.2 : ℝ) = w.2 := congrArg Subtype.val (projIcc_of_mem zero_le_one hw)
  change e (D.complexStructure.tangentEndomorphism (w.2, S.tube (w, 0)) (e.symm v)) =
    A.symm (D.complexStructure.tangentEndomorphism ((q.2 : ℝ), u.map q) (A v))
  apply e.symm.injective
  rw [e.symm_apply_apply, he, he, A.apply_symm_apply, ht, hY]

end JainFirst.Pairwise.TrineAmbient
