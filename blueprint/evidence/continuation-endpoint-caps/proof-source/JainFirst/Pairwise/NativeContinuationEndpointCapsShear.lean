module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionGauge
public import JainFirst.StripCapsChart

/-!
# Endpoint caps with the original full straightened chord

The original zero-Hamiltonian end is a point. The time-tapered paper shear
turns it into a generally nonconstant full chord path. These definitions push
an actual radial cap by exactly that shear. Both the cap and the attaching
slice use the same smooth transverse reparametrization.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {D : Type} [Fintype D] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

/-- The literal full endpoint path after straightening the lower boundary.
Its compact sphere coordinates are unchanged. -/
def endpointShearedPath (r : ℝ) (x : M) (t : ℝ) : M :=
  planarGaugeMotion W (-((1 - t) * r)) x

/-- Push an actual cap by the endpoint shear. The transverse flattening is
the same one used by `stripChartCap`; this makes the attaching side literal. -/
def endpointShearedCap (r : ℝ) (cap : Point → M) (z : Point) : M :=
  endpointShearedPath W r (cap z) (Real.smoothTransition z.2)

theorem contMDiff_endpointShearedPath (r : ℝ) (x : M) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (endpointShearedPath W r x) := by
  have hc : ContDiff ℝ ∞ (fun t : ℝ ↦ -((1 - t) * r)) :=
    ((contDiff_const.sub contDiff_id).mul contDiff_const).neg
  exact (contMDiff_planarGaugeMotion W).comp
    (hc.contMDiff.prodMk contMDiff_const)

/-- The pushed cap is smooth in the original full product. -/
theorem contMDiff_endpointShearedCap (r : ℝ) {cap : Point → M}
    (hcap : ContMDiff 𝓘(ℝ, Point) I ∞ cap) :
    ContMDiff 𝓘(ℝ, Point) I ∞ (endpointShearedCap W r cap) := by
  have hc : ContDiff ℝ ∞
      (fun z : Point ↦ -((1 - Real.smoothTransition z.2) * r)) :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_snd)).mul
      contDiff_const).neg
  exact (contMDiff_planarGaugeMotion W).comp (hc.contMDiff.prodMk hcap)

omit [Fintype D] in
/-- The centre side is the flattened full endpoint path, without collapsing
the planar segment introduced by the shear. -/
theorem endpointShearedCap_zero (r : ℝ) {cap : Point → M} {x : M}
    (hcap : ∀ t, cap (0, t) = x) (t : ℝ) :
    endpointShearedCap W r cap (0, t) =
      endpointShearedPath W r x (Real.smoothTransition t) := by
  simp only [endpointShearedCap, hcap]

omit [Fintype D] in
/-- The attaching side keeps the same transverse parametrization as the
radial cap, including its endpoint flattening. -/
theorem endpointShearedCap_one (r : ℝ) {cap : Point → M} {v : ℝ → M}
    (hcap : ∀ t, cap (1, t) = v (Real.smoothTransition t)) (t : ℝ) :
    endpointShearedCap W r cap (1, t) =
      endpointShearedPath W r (v (Real.smoothTransition t)) (Real.smoothTransition t) := by
  simp only [endpointShearedCap, hcap]

omit [Fintype D] in
@[simp] theorem endpointShearedCap_upper (r : ℝ) (cap : Point → M) (s : ℝ) :
    endpointShearedCap W r cap (s, 1) = cap (s, 1) := by
  simp [endpointShearedCap, endpointShearedPath]

omit [Fintype D] in
/-- An original lower cap side is carried onto the same fixed outgoing
graph used by the paper's boundary straightening. -/
theorem endpointShearedCap_lower (forward : Bool) (c : ChordInterval)
    {cap : Point → M} (K : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (hcap : ∀ s, cap (s, 0) ∈ cobordismFixedBoundaryLower (movingProfile W forward c) K)
    (s : ℝ) :
    endpointShearedCap W (movingBoundaryClock forward c) cap (s, 0) ∈
      cobordismFixedBoundaryLower W.outgoingProfile K := by
  apply (planarGaugeMotion_lower_iff W forward c _ K).mp
  have he : planarGaugeMotion W (movingBoundaryClock forward c)
      (endpointShearedCap W (movingBoundaryClock forward c) cap (s, 0)) = cap (s, 0) := by
    simp only [endpointShearedCap, endpointShearedPath,
      Real.smoothTransition.zero, sub_zero, one_mul]
    rw [planarGaugeMotion_add, add_neg_cancel, planarGaugeMotion_zero]
  exact he.symm ▸ hcap s

omit [Fintype D] in
/-- A fixed upper cap side is unchanged pointwise. -/
theorem endpointShearedCap_upper_mem (r : ℝ) {cap : Point → M} {U : Set M}
    (hcap : ∀ s, cap (s, 1) ∈ U) (s : ℝ) :
    endpointShearedCap W r cap (s, 1) ∈ U := by
  rw [endpointShearedCap_upper]
  exact hcap s

/-- The sheared attaching side is the literal cut of the already published
full compactified straightening, with the original cut and original map. -/
theorem endpointShearedCap_one_eq_pullback (forward : Bool)
    (u : C(Square, M)) {s r : ℝ} {cap : Point → M}
    (hclock : movingBoundaryClock forward (stripParameter s) = r)
    (hcap : ∀ t, cap (1, t) = stripMap u (s, Real.smoothTransition t)) (t : ℝ) :
    endpointShearedCap W r cap (1, t) =
      stripMap (planarGaugePullbackCenter W forward u) (s, Real.smoothTransition t) := by
  have ht : (Real.smoothTransition t : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hθ : (chordParameter (Real.smoothTransition t) : ℝ) = Real.smoothTransition t := by
    change (projIcc (0 : ℝ) 1 zero_le_one (Real.smoothTransition t) : ℝ) = _
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  simp only [endpointShearedCap, endpointShearedPath, hcap,
    stripMap, planarGaugePullbackCenter, ContinuousMap.coe_mk,
    taperedGaugeClock, hθ, hclock]

/-- The retained end readout is the complete straightened chord, even when
the corresponding planar path is nonconstant. -/
theorem endpointShearedPath_eq_pullback_end (forward : Bool)
    (u : C(Square, M)) (c : ChordInterval) {x : M}
    (hend : ∀ t, u (c, t) = x) (t : ChordInterval) :
    endpointShearedPath W (movingBoundaryClock forward c) x (t : ℝ) =
      planarGaugePullbackCenter W forward u (c, t) := by
  simp only [endpointShearedPath, planarGaugePullbackCenter, ContinuousMap.coe_mk,
    taperedGaugeClock, hend]

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
