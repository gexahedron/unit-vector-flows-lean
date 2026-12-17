module

public import JainFirst.Pairwise.TrineSpatialResidualPrincipalCenter
public import JainFirst.Native.SphereProductAntipodalStructure
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Pairwise.TrineProductReindex
import all JainFirst.TiltedTorusRotations
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback

/-!
# Literal round principal parts on the prescribed height ends

The original spatial transport is made of actual round rotations. Its
section derivative therefore has literally one fixed round principal
matrix wherever the target datum is round. This is the end condition of
the direct height route, and does not apply to the older non-round frozen
structure without a separate argument.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 TrineReindex NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 160000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Fibre" => TrineArcFibre
local notation "Indexed" => (Fin 3 → EuclideanSpace ℝ (Fin 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "mid" => (stripTransportMidpoint, stripTransportMidpoint)
local notation "tail" out => (ite (out = true) (atBot : Filter ℝ) atTop)
local notation "side" out => (ite (out = true) chordStart chordFinish)
local notation "J₀" => triangleProductStructure

variable (f : C(Square, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))

private theorem toPi_roundStructure (p : TrineProduct) (v : Fibre) (i : Fin 3) :
    (mfderiv I₃ Iπ toPi p (J₀ p v) : Indexed) i =
      roundSphereStructure (toPi p i) ((mfderiv I₃ Iπ toPi p v : Indexed) i) := by
  rw [toPi_derivative, toPi_derivative, triangleProductStructure_round_apply]
  fin_cases i <;> rfl

private theorem toPi_derivative_eq_fibreEquiv (p : TrineProduct) (v : Fibre) :
    mfderiv I₃ Iπ toPi p v = trineSpatialFibreEquiv v := by
  rw [toPi_derivative]
  funext i
  fin_cases i <;> rfl

/-- The actual central frame intertwines the round structure of its
reference tangent fibre with the actual round structure at each target. -/
theorem trineSpatialCenterFrame_round (q : Square) (v : Fibre) :
    J₀ (f q) (trineSpatialCenterFrame f T q v) =
      trineSpatialCenterFrame f T q (J₀ (f mid) v) := by
  let P := trineSpatialIndexedMap f
  let a := P mid
  let g := T.rotations q
  let R := TiltedTorus.productRotation g
  let j := trineSpatialFibreEquiv
  have ha : R a = P q := T.rotation_base_eq q
  apply j.injective
  rw [← toPi_derivative_eq_fibreEquiv (f q), ← toPi_derivative_eq_fibreEquiv (f q)]
  funext i
  rw [toPi_roundStructure, trineSpatialCenterFrame_toPi, trineSpatialCenterFrame_toPi]
  have h1 (v : Fibre) : (T.tangentFromModel q (j v) : Indexed) i =
      mfderiv (𝓡 2) (𝓡 2) (TiltedTorus.sphereRotation (g i)) (a i) (j v i) := by
    have H := T.tangentFromModel_apply q (j v)
    change (T.tangentFromModel q (j v) : Indexed) = mfderiv Iπ Iπ R a (j v) at H
    exact (congrFun H i).trans (TiltedTorus.mfderiv_productRotation (D := Fin 3) g a (j v) i)
  have h2 : (j (J₀ (f mid) v)) i = roundSphereStructure (a i) (j v i) := by
    have H := toPi_roundStructure (f mid) v i
    simpa only [toPi_derivative_eq_fibreEquiv, a, P, j, trineSpatialIndexedMap_apply] using H
  rw [h1, h1, h2]
  have h3 : TiltedTorus.sphereRotation (g i) (a i) = toPi (f q) i := congrFun ha i
  rw [← h3]
  exact ((SmoothAlmostComplexStructure.eq_pullback_iff (TiltedTorus.sphereRotation (g i))
    TiltedTorus.sphereStructure).mp (TiltedTorus.pullback_sphereRotation_structure (g i)).symm
      (a i) (j v i)).symm

/-- Agreement with the actual round target at a point gives the fixed
reference round model for the true compactified principal at that point. -/
theorem trineSpatialCompactPrincipal_eq_round
    (D : StripData trineProductForm) (q : Square)
    (hJ : ∀ v : TangentSpace I₃ (f q), D.complexStructure.tangentEndomorphism ((q.2 : ℝ), f q) v =
      J₀ (f q) v) (v : Fibre) :
    trineSpatialCompactPrincipal f T D q v = J₀ (f mid) v := by
  rw [trineSpatialCompactPrincipal_apply, hJ, trineSpatialCenterFrame_round,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Compactification at a literal constant end confines the entire width to
each fixed open neighbourhood of that same chord. -/
private theorem trineSpatial_eventually_tail_mem_of_constantEnd
    (out : Bool) {a : TrineProduct} (ha : ∀ t, f (side out, t) = a)
    {U : Set TrineProduct} (hU : IsOpen U) (haU : a ∈ U) :
    ∀ᶠ s in tail out, ∀ t ∈ Icc (0 : ℝ) 1, stripMap f (s, t) ∈ U := by
  have hu : ({side out} : Set ChordInterval) ×ˢ (univ : Set ChordInterval) ⊆ f ⁻¹' U := by
    rintro ⟨x, y⟩ ⟨hx, _⟩
    obtain rfl := mem_singleton_iff.mp hx
    change f (side out, y) ∈ U
    rw [ha y]
    exact haU
  obtain ⟨V, W, hV, _, hV₀, hW, hVW⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (hU.preimage f.continuous) hu
  have hV' : V ∈ 𝓝 (side out) := hV.mem_nhds (hV₀ (mem_singleton _))
  have hs : ∀ᶠ s in tail out, stripParameter s ∈ V := by
    cases out
    · exact stripParameter_tendsto_atTop.eventually hV'
    · exact stripParameter_tendsto_atBot.eventually hV'
  exact hs.mono fun s hs t _ ↦ hVW ⟨hs, hW (mem_univ (chordParameter t))⟩

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}

/-- The true unweighted principal slot of the actual weighted derivative is
literally round on each prescribed constant-chord tail. The time-dependent
datum need not be round on the compact middle. -/
theorem trineSpatialResidualPrincipal_eventually_eq_round
    (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (out : Bool) {a : TrineProduct} (ha : ∀ t, (if out then output else input).val t = a)
    {U : Set TrineProduct} (hU : IsOpen U) (haU : a ∈ U)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, ∀ v : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) v = J₀ p v) :
    ∀ᶠ s in tail out, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Fibre,
      trineSpatialResidualPrincipal u.map D (trineSpatialResidualJetAt u.map T (s, t), 0) v =
        J₀ (u.map mid) v := by
  have hEnd (t : ChordInterval) : u.map (side out, t) = a := by
    cases out
    · exact (u.atInput t).trans (ha t)
    · exact (u.atOutput t).trans (ha t)
  filter_upwards [trineSpatial_eventually_tail_mem_of_constantEnd u.map out hEnd hU haU] with s hst
  intro t ht v
  let q := (stripParameter s, chordParameter t)
  have hq : u.map q ∈ U := hst t ht
  exact (trineSpatialResidualPrincipal_at_center u T (s, t) ht v).trans
    (trineSpatialCompactPrincipal_eq_round u.map T D q
      (hJ (q.2 : ℝ) q.2.property _ hq) v)

end JainFirst.Pairwise.TrineAmbient
