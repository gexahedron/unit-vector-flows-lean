module

public import JainFirst.Pairwise.TrineSpatialResidualCompactCenter
public import JainFirst.Pairwise.TrineSpatialMaslovPlaneReadout
import all JainFirst.Pairwise.TrineSpatialCompactTubeChart

/-!
# Exact three-column trace frames from the physical velocity readout

The lower and upper boundary velocity spans can be read in the actual
compact spatial frame using its existing Gram inverse. Since each physical
trace plane and the axis space have dimension three, the spanning inclusion
already gives equality of the ranges and injectivity. This also applies at
the full compactified boundary corners, not only at finite parameters.
-/

@[expose] public noncomputable section

open Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Q" => ChordInterval × ChordInterval
local notation "R³" => Fin 3 → ℝ
local notation "Ambient" => Fin 3 → Vec3
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "dι" => mfderiv I₃ Iₐ trineSpatialInclusion
local notation "Feat" => TrineSpatialFeatures
local notation "edge" j:max => (ite (j = true) chordFinish chordStart : ChordInterval)
local notation "B" => trineArcBrane

variable (f : C(Q, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))

/-- The actual smooth Gram readout is defined on this open feature set
containing the entire compact square's central features. -/
def trineSpatialIndexGramDomain : Set Feat :=
  (fun z : Feat ↦ (z, (0 : Fibre))) ⁻¹' trineSpatialResidualDomain f

theorem isOpen_trineSpatialIndexGramDomain : IsOpen (trineSpatialIndexGramDomain f) :=
  (isOpen_trineSpatialResidualDomain f).preimage (continuous_id.prodMk continuous_const)

theorem trineSpatialFeatures_mem_indexGramDomain (q : Q) :
    trineSpatialFeatures f T q ∈ trineSpatialIndexGramDomain f := by
  obtain ⟨U, r, _, hr, hR, hD⟩ := exists_trineSpatialResidualDomain f T
  exact hD ⟨hR (mem_range_self q), Metric.mem_ball_self hr⟩

/-- Apply the genuine Gram readout to the actual physical infinitesimal
velocity at the real zero-displacement point of the finite formula. -/
def trineSpatialIndexAxisGram (vel : Ambient → R³ →L[ℝ] Ambient) (z : Feat) : R³ →L[ℝ] Fibre :=
  (trineSpatialResidualRead f (z, 0)).comp (vel (trineSpatialResidualAmbient f (z, 0)))

theorem contDiffOn_trineSpatialIndexAxisGram (vel : Ambient → R³ →L[ℝ] Ambient)
    (hVel : ContDiff ℝ ∞ vel) :
    ContDiffOn ℝ ∞ (trineSpatialIndexAxisGram f vel) (trineSpatialIndexGramDomain f) := by
  let e (z : Feat) : Feat × Fibre := (z, 0)
  have he : ContDiff ℝ ∞ e := contDiff_id.prodMk contDiff_const
  have hh : MapsTo e (trineSpatialIndexGramDomain f) (trineSpatialResidualDomain f) := fun _ h ↦ h
  exact ((contDiffOn_trineSpatialResidualRead f).comp he.contDiffOn hh).clm_comp
    (hVel.comp ((contDiff_trineSpatialResidualAmbient f).comp he)).contDiffOn

variable (hEdge : ∀ (j : Bool) (t : I), f (t, edge j) ∈ (B j).support)

/-- The literal original trace plane at an arbitrary compactified edge
point, including each end's two boundary corners. -/
def trineSpatialIndexCompactTracePlane (j : Bool) (t : I) : Submodule ℝ Fibre :=
  branePlaneInFrame (B j) (f (t, edge j)) (hEdge j t)
    (trineSpatialCenterFrame f T (t, edge j))

theorem trineSpatialIndexCompactTracePlane_mem (j : Bool) (t : I) (v : Fibre) :
    v ∈ trineSpatialIndexCompactTracePlane f T hEdge j t ↔
      (B j).TangentAt (f (t, edge j)) (trineSpatialCenterFrame f T (t, edge j) v) :=
  branePlaneInFrame_mem _ _ _ _ (trineArcBrane_isSmoothEmbedding j).isEmbedding.injective v

theorem trineSpatialIndexCompactTracePlane_finrank (j : Bool) (t : I) :
    finrank ℝ (trineSpatialIndexCompactTracePlane f T hEdge j t) = 3 := by
  let := trineArcBrane_isManifold j
  exact (branePlaneInFrame_finrank _ _ _ _ (trineArcBrane_isSmoothEmbedding j).isImmersion).trans
    (trineArcBrane_finrank j)

/-- Reading three axes into the actual physical trace represents exactly
the true original plane. Only the genuine tangent-to-velocity readout is
needed: dimension rules out extraneous columns. -/
theorem trineSpatialIndexAxisGram_range_and_injective (j : Bool) (t : I)
    (vel : Ambient → R³ →L[ℝ] Ambient)
    (hSpan : ∀ v : TangentSpace I₃ (f (t, edge j)), (B j).TangentAt (f (t, edge j)) v →
      ∃ a : R³, vel (trineSpatialInclusion (f (t, edge j))) a = (dι (f (t, edge j))) v) :
    let K := trineSpatialIndexAxisGram f vel (trineSpatialFeatures f T (t, edge j))
    K.range = trineSpatialIndexCompactTracePlane f T hEdge j t ∧ Injective K := by
  let q : Q := (t, edge j)
  let K := trineSpatialIndexAxisGram f vel (trineSpatialFeatures f T q)
  let P := trineSpatialIndexCompactTracePlane f T hEdge j t
  change K.range = P ∧ Injective K
  have hLe : P ≤ K.range := by
    intro v hv
    have hT := (trineSpatialIndexCompactTracePlane_mem f T hEdge j t v).mp hv
    obtain ⟨a, ha⟩ := hSpan (trineSpatialCenterFrame f T q v) hT
    refine ⟨a, ?_⟩
    change trineSpatialResidualRead f (trineSpatialFeatures f T q, 0)
      (vel (trineSpatialResidualAmbient f (trineSpatialFeatures f T q, 0)) a) = v
    rw [trineSpatialResidualAmbient_eq_compactTube f T q, trineSpatialCompactTube_zero f T q, ha,
      trineSpatialResidualRead_at_compactCenter]
    exact ContinuousLinearEquiv.symm_apply_apply _ _
  have hP : finrank ℝ P = 3 := trineSpatialIndexCompactTracePlane_finrank f T hEdge j t
  have hR : finrank ℝ R³ = 3 := by simp
  have hK : finrank ℝ K.range ≤ 3 := (LinearMap.finrank_range_le K.toLinearMap).trans_eq hR
  have hRange : K.range = P :=
    (Submodule.eq_of_le_of_finrank_le hLe (hK.trans_eq hP.symm)).symm
  refine ⟨hRange, ?_⟩
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  have hh := LinearMap.finrank_range_add_finrank_ker K.toLinearMap
  change finrank ℝ K.range + finrank ℝ K.toLinearMap.ker = finrank ℝ R³ at hh
  rw [hRange, hP, hR] at hh
  omega

end JainFirst.Pairwise.TrineAmbient
