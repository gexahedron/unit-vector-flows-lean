module

public import JainFirst.Pairwise.TrineSpatialSectionEndLimits
public import JainFirst.Native.StripAnalysis.StripPlaneProjectionTails
import all JainFirst.Floer.Strip
import all JainFirst.Native.BlockF2TraceBound

/-!
# The true features restricted to each actual trine boundary

On a fixed boundary the transverse variable is held at its literal endpoint.
The genuine native first-jet decay theorem then gives a decaying full
derivative for this horizontally extended field. Its limit is the exact
compactified corner, not an arbitrary matching vector.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Pt" => ℝ × ℝ
local notation "Q" => ChordInterval × ChordInterval
local notation "Feat" => TrineSpatialFeatures
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "tail" b:max => (ite (b = true) (atBot : Filter ℝ) atTop)
local notation "side" b:max => (ite (b = true) chordStart chordFinish : ChordInterval)
local notation "edge" j:max => (ite (j = true) chordFinish chordStart : ChordInterval)

/-- The literal edge value, extended constantly in the transverse argument
so that its within-strip derivative has only the true longitudinal component. -/
def trineSpatialIndexTraceFeature (f : C(Q, TrineProduct))
    (T : StripProductTransport (trineSpatialIndexedMap f)) (j : Bool) (z : Pt) : Feat :=
  trineSpatialFeatures f T (stripParameter z.1, edge j)

theorem trineSpatialIndexTraceFeature_eq_finite (f : C(Q, TrineProduct))
    (T : StripProductTransport (trineSpatialIndexedMap f)) (j : Bool) (z : Pt) :
    trineSpatialIndexTraceFeature f T j z =
      trineSpatialResidualFeatureMap f T (z.1, (edge j : ℝ)) := by
  have he : chordParameter (edge j : ℝ) = edge j :=
    projIcc_of_mem zero_le_one (edge j).property
  change trineSpatialFeatures f T (stripParameter z.1, edge j) =
    trineSpatialFeatures f T (stripParameter z.1, chordParameter (edge j : ℝ))
  rw [he]

/-- Every actual finite horizontal feature trace is smooth in the real
longitudinal variable, including the two native boundary labels. -/
theorem contDiff_trineSpatialIndexTraceFeature (f : C(Q, TrineProduct))
    (T : StripProductTransport (trineSpatialIndexedMap f))
    (hf : ContMDiffOn 𝓘(ℝ, Pt) I₃ ∞ (stripMap f) closedStrip) (j : Bool) :
    ContDiff ℝ ∞ (trineSpatialIndexTraceFeature f T j) := by
  let e (z : Pt) := (z.1, (edge j : ℝ))
  have he : ContDiff ℝ ∞ e := contDiff_fst.prodMk contDiff_const
  have h : MapsTo e univ closedStrip := fun _ _ ↦ (edge j).property
  exact contDiffOn_univ.mp (((contDiffOn_trineSpatialResidualFeatureMap f T hf).comp
    he.contDiffOn h).congr (fun z _ ↦ trineSpatialIndexTraceFeature_eq_finite f T j z))

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
local notation "K" => trineSpatialIndexedMap u.map

/-- The actual smooth three-column boundary coefficient can use this C¹
feature profile at either edge of either original compactified end. -/
theorem exists_trineSpatial_indexTraceFeature_tail_C1
    (hCert : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate K i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (out : Bool) {a : TrineProduct} (ha : ∀ t, (if out then output else input).val t = a)
    (j : Bool) :
    ∃ C > (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (trineSpatialIndexTraceFeature u.map T j) closedStrip (s, t) ∧
      ‖trineSpatialIndexTraceFeature u.map T j (s, t) - trineSpatialFeatures u.map T (side out, edge j)‖ +
      ‖fderivWithin ℝ (trineSpatialIndexTraceFeature u.map T j) closedStrip (s, t)‖ ≤
        C * Real.exp (-γ * |s|) := by
  let τ : ℝ := edge j
  have hτ : τ ∈ Icc (0 : ℝ) 1 := (edge j).property
  have hτp : chordParameter τ = edge j := projIcc_of_mem zero_le_one hτ
  let F := trineSpatialResidualFeatureMap u.map T
  let G := trineSpatialIndexTraceFeature u.map T j
  have hG : G = F ∘ (fun z : Pt ↦ (z.1, τ)) :=
    funext (trineSpatialIndexTraceFeature_eq_finite u.map T j)
  let v₀ := trineSpatialFeatures u.map T (side out, edge j)
  have he₀ : trineSpatialResidualLimitJet u.map T out τ = (v₀, (0, (1, 0, 0))) := by
    unfold trineSpatialResidualLimitJet
    rw [hτp]
  have hF := contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth
  obtain ⟨C, hC, hJet⟩ := exists_trineSpatialResidualJet_exp_limit u T hCert hγ hDecay out ha
  refine ⟨C + C, add_pos hC hC, ?_⟩
  filter_upwards [hJet] with s hs
  intro t ht
  let D₀ := fderivWithin ℝ F closedStrip (s, τ) (1, 0)
  have hd : HasDerivAt (fun r : ℝ ↦ F (r, τ)) D₀ s :=
    hasDerivAt_closedStrip_horizontal hτ (hF.differentiableOn (by simp) (s, τ) hτ)
  have hf : HasFDerivAt G
      ((ContinuousLinearMap.toSpanSingleton ℝ D₀).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (s, t) := by
    have he : G = (fun r : ℝ ↦ F (r, τ)) ∘ (Prod.fst : Pt → ℝ) := hG
    rw [he]
    exact hd.hasFDerivAt.comp (s, t) hasFDerivAt_fst
  have hD : ‖fderivWithin ℝ G closedStrip (s, t)‖ ≤ ‖D₀‖ := by
    rw [hf.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_closedStrip (s, t) ht)]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)
  let δJet := trineSpatialResidualJetAt u.map T (s, τ) - trineSpatialResidualLimitJet u.map T out τ
  have hVal : ‖G (s, t) - v₀‖ ≤ ‖δJet‖ := by
    rw [hG]
    change ‖F (s, τ) - v₀‖ ≤ ‖δJet‖
    have hh : δJet.1 = F (s, τ) - v₀ := by
      change ((trineSpatialResidualJetAt u.map T (s, τ)).1 -
        (trineSpatialResidualLimitJet u.map T out τ).1) = _
      rw [he₀]
      rfl
    simpa only [hh] using norm_fst_le δJet
  have hDer : ‖D₀‖ ≤ ‖δJet‖ := by
    have hh : δJet.2.1 = D₀ := by
      change (trineSpatialResidualJetAt u.map T (s, τ)).2.1 -
        (trineSpatialResidualLimitJet u.map T out τ).2.1 = _
      rw [he₀]
      exact sub_zero _
    simpa only [hh] using (norm_fst_le δJet.2).trans (norm_snd_le δJet)
  refine ⟨hf.differentiableAt.differentiableWithinAt, ?_⟩
  change ‖G (s, t) - v₀‖ + ‖fderivWithin ℝ G closedStrip (s, t)‖ ≤ _
  rw [add_mul]
  exact add_le_add (hVal.trans (hs τ hτ)) ((hD.trans hDer).trans (hs τ hτ))

end JainFirst.Pairwise.TrineAmbient
