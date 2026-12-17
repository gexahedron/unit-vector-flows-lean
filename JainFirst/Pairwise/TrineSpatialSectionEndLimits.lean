module

public import JainFirst.Pairwise.TrineSpatialSectionBackground
public import JainFirst.Pairwise.TrineSpatialResidualCoefficients
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Pairwise.TrineProductReindex

/-!
# Literal asymptotic coefficients of the realized trine strip derivative

Both native derivative slots converge to the evaluation on the actual
constant-chord feature face. In particular the transverse jet keeps its
unit time component. This is a uniform statement about the whole closed
strip width, not pointwise convergence at one transverse time.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface TrineReindex
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Fibre" => TrineArcFibre
local notation "Jets" => TrineSpatialJetFeatures
local notation "S" => Floer.closedStrip
local notation "P" => (Fin 3 → UnitSphere)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" out => (ite (out = true) (atBot : Filter ℝ) atTop)
local notation "side" out => (ite (out = true) chordStart chordFinish)
local notation "𝓛" => (Fibre →L[ℝ] Fibre)

/-- Actual end features, with the correct limiting first derivatives. -/
def trineSpatialResidualLimitJet (f : C(Square, TrineProduct))
    (T : StripProductTransport (trineSpatialIndexedMap f)) (out : Bool) (t : ℝ) : Jets :=
  (trineSpatialFeatures f T (side out, chordParameter t), (0, (1, 0, 0)))

/-- The two actual linearized coefficients read from the genuine first jets. -/
def trineSpatialResidualLinearCoefficients (f : C(Square, TrineProduct))
    (D : StripData trineProductForm) (b : Jets) : 𝓛 × 𝓛 :=
  (trineSpatialResidualPrincipal f D (b, 0),
    fderiv ℝ (fun x : Fibre ↦ trineSpatialResidualZeroth f D (b, x)) 0)


variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
local notation "K" => trineSpatialIndexedMap u.map
local notation "feature" => trineSpatialResidualFeatureMap u.map T
local notation "b∞" => trineSpatialResidualLimitJet u.map T

/-- The true feature jets converge uniformly to the literal end readout, at
the rate inherited from the original native coordinate estimates. -/
theorem exists_trineSpatialResidualJet_exp_limit
    (hCert : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate K i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (out : Bool) {a : TrineProduct} (ha : ∀ t, (if out then output else input).val t = a) :
    ∃ B > (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Width,
      ‖trineSpatialResidualJetAt u.map T (s, t) - b∞ out t‖ ≤ B * Real.exp (-γ * |s|) := by
  obtain ⟨hm, B, hB, h⟩ := exists_trineSpatialFeature_end_C1 u T hCert hγ hDecay out ha
  have hside : (if (!out) = true then chordFinish else chordStart) = side out := by cases out <;> rfl
  have htail : (if (!out) = true then (atTop : Filter ℝ) else atBot) = tail out := by cases out <;> rfl
  rw [hside] at hm h
  rw [htail] at h
  let R : Point → Fin 3 → Fin 3 → ℝ := fun w i ↦ ofLp (stripMap K w i : Vec3)
  let M := stripMap T.matrixMap
  let R₀ : Fin 3 → Fin 3 → ℝ := fun i ↦ ofLp (toPi a i : Vec3)
  let M₀ := T.matrixMap (side out, stripTransportMidpoint)
  have hend (t : ChordInterval) : K (side out, t) = toPi a := by
    rw [trineSpatialIndexedMap_apply]
    apply congrArg toPi
    cases out
    · exact (u.atInput t).trans (ha t)
    · exact (u.atOutput t).trans (ha t)
  have hEndQ (t : ℝ) (ht : t ∈ Width) :
      trineSpatialFeatures u.map T (side out, chordParameter t) = (t, R₀, M₀) := by
    change ((chordParameter t : ℝ), (fun i ↦ ofLp (K (side out, chordParameter t) i : Vec3)),
      T.matrixMap (side out, chordParameter t)) = _
    rw [hend, hm]
    exact Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one ht)) rfl
  have hR : ContDiffOn ℝ ∞ R S := by
    apply contDiffOn_pi.2
    intro i
    have hi : ContMDiff Iπ (𝓡 2) ∞ (fun q : P ↦ q i) := contMDiff_apply (i := i)
    exact ((contMDiff_unitSphere_raw.comp (hi.comp contMDiff_toPi)).comp_contMDiffOn u.smooth).contDiffOn
  have hM : ContDiffOn ℝ ∞ M S := T.matrixMap_smooth
  have hEq : EqOn feature (fun z : Point ↦ (z.2, R z, M z)) S := by
    intro z hz
    exact Prod.ext (trineSpatialResidualFeatureMap_time u.map T hz) rfl
  have hDf (z : Point) (hz : z ∈ S) :
      fderivWithin ℝ feature S z =
        (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          ((fderivWithin ℝ R S z).prod (fderivWithin ℝ M S z)) := by
    rw [fderivWithin_congr' hEq hz]
    exact (hasFDerivAt_snd.hasFDerivWithinAt.prodMk
      (((hR.differentiableOn (by simp)) z hz).hasFDerivWithinAt.prodMk
        ((hM.differentiableOn (by simp)) z hz).hasFDerivWithinAt)).fderivWithin
          (uniqueDiffOn_closedStrip z hz)
  refine ⟨B,hB, ?_⟩
  filter_upwards [h] with s hs
  intro t ht
  let w : Point := (s, t)
  let R' := fderivWithin ℝ R S w
  let M' := fderivWithin ℝ M S w
  let E := B * Real.exp (-γ * |s|)
  have hh : ‖R w - R₀‖ + ‖R'‖ + ‖M w - M₀‖ + ‖M'‖ ≤ E := hs t ht
  have hE : 0 ≤ E := mul_nonneg hB.le (Real.exp_nonneg _)
  have h₀ : ‖R w - R₀‖ ≤ E := by
    linarith only [hh, norm_nonneg R', norm_nonneg (M w - M₀), norm_nonneg M']
  have h₁ : ‖M w - M₀‖ ≤ E := by
    linarith only [hh, norm_nonneg R', norm_nonneg (R w - R₀), norm_nonneg M']
  have hdR : ‖R'‖ ≤ E := by
    linarith only [hh, norm_nonneg M', norm_nonneg (R w - R₀), norm_nonneg (M w - M₀)]
  have hdM : ‖M'‖ ≤ E := by
    linarith only [hh, norm_nonneg R', norm_nonneg (R w - R₀), norm_nonneg (M w - M₀)]
  have hjet {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (L : Point →L[ℝ] V) (x : Point) (hx : ‖x‖ = 1) (hL : ‖L‖ ≤ E) : ‖L x‖ ≤ E :=
    (L.le_opNorm x).trans (by rw [hx, mul_one]; exact hL)
  have hua : ‖((1, 0) : Point)‖ = 1 := by norm_num [Prod.norm_def]
  have hub : ‖((0, 1) : Point)‖ = 1 := by norm_num [Prod.norm_def]
  change ‖trineSpatialResidualJetAt u.map T w - b∞ out t‖ ≤ E
  rw [trineSpatialResidualJetAt, trineSpatialResidualLimitJet, hDf w ht, hEq ht, hEndQ t ht]
  change ‖(((t, R w, M w) : TrineSpatialFeatures),
    ((0, R' (1, 0), M' (1, 0)), (1, R' (0, 1), M' (0, 1)))) -
    (((t, R₀, M₀) : TrineSpatialFeatures), (0, (1, 0, 0)))‖ ≤ E
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    sub_self, sub_zero, norm_zero, max_le_iff]
  exact ⟨⟨hE, h₀, h₁⟩, ⟨hE, hjet R' _ hua hdR, hjet M' _ hua hdM⟩,
    hE, hjet R' _ hub hdR, hjet M' _ hub hdM⟩

end JainFirst.Pairwise.TrineAmbient
