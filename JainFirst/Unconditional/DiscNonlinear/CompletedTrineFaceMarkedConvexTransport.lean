module

public import JainFirst.Floer.V4.PairExistence.FiniteSphereTransport

/-! Construct transport once over a fixed marked disc, before choosing
its original insertion scale. This isolates the only subdivision from the
degenerating strip coordinates. -/

@[expose] public noncomputable section

open Function Matrix Metric Set TauCeti WithLp
open scoped ContDiff Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
abbrev markedDiscRawVector (x : UnitSphere) : R³ := ofLp (x : Vec3)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The marked point is the single anchor of the same convex disc, not
chosen after the strip insertion scale. -/
theorem exists_marked_convex_sphere_transport {K : Set X} (hK : IsCompact K)
    (hConv : Convex ℝ K) {m : X} (hm : m ∈ K) (f : X → UnitSphere)
    (hC : ContinuousOn f K) (hf : ContDiffOn ℝ ∞ (fun q ↦ (markedDiscRawVector (f q) : R³)) K) :
    ∃ R : X → M₃, ContDiffOn ℝ ∞ R K ∧
      (∀ q ∈ K, R q ∈ SO₃) ∧ (∀ q ∈ K, R q *ᵥ markedDiscRawVector (f m) = markedDiscRawVector (f q)) ∧ R m = 1 := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let a (t : ChordInterval) (q : X) : X :=
    (1 - (t : ℝ)) • m + (t : ℝ) • q
  have ha (t : ChordInterval) {q : X} (hq : q ∈ K) : a t q ∈ K :=
    hConv hm hq (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
  let φ : ChordInterval × K → K := fun w ↦ ⟨a w.1 w.2, ha w.1 w.2.property⟩
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk
    change Continuous (fun w : ChordInterval × K ↦
      (1 - (w.1 : ℝ)) • m + (w.1 : ℝ) • (w.2 : X))
    have ht : Continuous (fun w : ChordInterval × K ↦ (w.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).smul continuous_const).add
      (ht.smul (continuous_subtype_val.comp continuous_snd))
  have hfc : Continuous (fun q : K ↦ f q) :=
    continuousOn_iff_continuous_domRestrict.mp hC
  let H : C(ChordInterval × K, UnitSphere) :=
    ⟨fun w ↦ f (φ w), hfc.comp hφ⟩
  obtain ⟨n, hn⟩ := exists_sphereTransportSubdivision H
  let v (j : ℕ) (q : X) : R³ :=
    markedDiscRawVector (f (a (sphereTransportSubdivision n j) q))
  have hvC (j : ℕ) : ContDiffOn ℝ ∞ (v j) K := by
    apply hf.comp ((contDiff_const.add (contDiff_const.smul contDiff_id)).contDiffOn)
    exact fun q hq ↦ ha (sphereTransportSubdivision n j) hq
  have hv1 (j : ℕ) (q : X) : v j q ⬝ᵥ v j q = 1 := unitSphere_dotProduct_self _
  have hvPair (j : ℕ) (hj : j < n + 1) (q : X) (hq : q ∈ K) :
      (v j q + v (j + 1) q) ⬝ᵥ (v j q + v (j + 1) q) ≠ 0 :=
    rotationPairDenominator_ne_zero_of_dist_lt (hn j hj ⟨q, hq⟩)
  let R (q : X) := sphereTransportMatrix (fun j ↦ v j q) (n + 1)
  refine ⟨R, contDiffOn_sphereTransportMatrix v (n + 1) (fun j _ ↦ hvC j)
     (fun j hj q hq ↦ hvPair j hj q hq), ?_, ?_, ?_⟩
  · intro q hq
    exact sphereTransportMatrix_mem_specialOrthogonal _ _ (fun j _ ↦ hv1 j q)
      (fun j hj ↦ hvPair j hj q hq)
  · intro q hq
    have hv0 : v 0 q = markedDiscRawVector (f m) := by
      simp [v, a, sphereTransportSubdivision_zero, chordStart]
    have hvn : v (n + 1) q = markedDiscRawVector (f q) := by
      simp [v, a, sphereTransportSubdivision_last, chordFinish]
    rw [← hv0, ← hvn]
    exact sphereTransportMatrix_mulVec _ _ (fun j _ ↦ hv1 j q)
      (fun j hj ↦ hvPair j hj q hq)
  · apply sphereTransportMatrix_eq_one_of_eq_const _ _ (hv1 0 m)
    intro j _
    have hsame (t : ChordInterval) : a t m = m := by
      dsimp only [a]
      rw [← add_smul, sub_add_cancel]
      exact one_smul ℝ m
    simp only [v, hsame]

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_marked_convex_sphere_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_marked_convex_sphere_transport
