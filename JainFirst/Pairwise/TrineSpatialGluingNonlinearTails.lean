module

public import JainFirst.Pairwise.TrineSpatialSectionEndLimits
public import JainFirst.Native.StripAnalysis.StripLongitudinalJet
import all JainFirst.Pairwise.TrineProductReindex
import all JainFirst.Pairwise.TrineSpatialCompactTubeFormula

/-!
# Full first-derivative limits for the actual gluing features

The certified native end estimates control the complete derivative in
operator norm. The limiting feature is smooth on the real time axis; on
the original closed width it is exactly the compactified physical end.
-/

public noncomputable section

open Filter Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface TrineReindex
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Floer.closedStrip
local notation "tail" out => (ite (out = true) (atBot : Filter ℝ) atTop)
local notation "side" out => (ite (out = true) chordStart chordFinish)
local notation "dt" => ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The exact constant-chord end has a smooth time extension, and the
original finite feature and its complete first derivative approach it
uniformly over the closed strip width. -/
theorem exists_trineSpatialGluingFeature_C1_limit
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (out : Bool) {a : TrineProduct}
    (ha : ∀ t, (if out then output else input).val t = a) :
    ∃ l : ℝ → TrineSpatialFeatures, ContDiff ℝ ∞ l ∧
      (∀ t : ChordInterval, l t = trineSpatialFeatures u.map T (side out,t)) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Width,
        ‖trineSpatialResidualFeatureMap u.map T (s,t)-l t‖ < ε ∧
        ‖fderivWithin ℝ (trineSpatialResidualFeatureMap u.map T) S (s,t)-
          (fderiv ℝ l t).comp dt‖ < ε := by
  let R₀ : Fin 3 → Fin 3 → ℝ := fun i ↦ ofLp (toPi a i : Vec3)
  let M₀ := T.matrixMap (side out,stripTransportMidpoint)
  let l (t : ℝ) : TrineSpatialFeatures := (t,R₀,M₀)
  have hl : ContDiff ℝ ∞ l := contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)
  have hdl (t : ℝ) : fderiv ℝ l t =
      (ContinuousLinearMap.id ℝ ℝ).prod
        ((0 : ℝ →L[ℝ] (Fin 3 → Fin 3 → ℝ)).prod
          (0 : ℝ →L[ℝ] (Fin 3 → Matrix (Fin 3) (Fin 3) ℝ))) :=
    ((hasFDerivAt_id t).prodMk ((hasFDerivAt_const R₀ t).prodMk
      (hasFDerivAt_const M₀ t))).fderiv
  have hSide : (if (!out) = true then chordFinish else chordStart) = side out := by
    cases out <;> rfl
  have hm := (exists_trineSpatialFeature_end_C1 u T hCert hγ hDecay out ha).1
  rw [hSide] at hm
  have hend (t : ChordInterval) : trineSpatialIndexedMap u.map (side out,t) = toPi a := by
    rw [trineSpatialIndexedMap_apply]
    apply congrArg toPi
    cases out
    · exact (u.atInput t).trans (ha t)
    · exact (u.atOutput t).trans (ha t)
  have hEnd (t : ChordInterval) : l t = trineSpatialFeatures u.map T (side out,t) := by
    dsimp only [trineSpatialFeatures,ContinuousMap.coe_mk,l]
    rw [hend,hm]
  have hEndR (t : ℝ) (ht : t ∈ Width) :
      trineSpatialResidualLimitJet u.map T out t = (l t,(0,(1,0,0))) := by
    rw [trineSpatialResidualLimitJet,← hEnd]
    have ht' : (chordParameter t : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    rw [ht']
  obtain ⟨B,hB,hTail⟩ := exists_trineSpatialResidualJet_exp_limit u T hCert hγ hDecay out ha
  have hAbs : Tendsto (fun s : ℝ ↦ |s|) (tail out) atTop := by
    cases out
    · exact tendsto_abs_atTop_atTop
    · exact tendsto_abs_atBot_atTop
  have hExp : Tendsto (fun s : ℝ ↦ (2*B)*Real.exp (-γ*|s|)) (tail out) (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (hAbs.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).const_mul (2*B)
    simpa only [mul_zero,Function.comp_apply] using h
  refine ⟨l,hl,hEnd,fun ε hε ↦ ?_⟩
  filter_upwards [hTail,hExp.eventually (gt_mem_nhds hε)] with s hs hSmall
  intro t ht
  let z : Point := (s,t)
  let j := trineSpatialResidualJetAt u.map T z - (l t,(0,(1,0,0)))
  have hj : ‖j‖ ≤ B*Real.exp (-γ*|s|) := by
    have h := hs t ht
    rw [hEndR t ht] at h
    exact h
  have hValue : ‖trineSpatialResidualFeatureMap u.map T z-l t‖ ≤ B*Real.exp (-γ*|s|) :=
    (norm_fst_le j).trans hj
  have hS : ‖fderivWithin ℝ (trineSpatialResidualFeatureMap u.map T) S z (1,0)‖ ≤
      B*Real.exp (-γ*|s|) := by
    have h := (norm_fst_le j.2).trans ((norm_snd_le j).trans hj)
    simpa only [j,trineSpatialResidualJetAt,Prod.fst_sub,Prod.snd_sub,sub_zero] using h
  have hT : ‖fderivWithin ℝ (trineSpatialResidualFeatureMap u.map T) S z (0,1)-(1,0,0)‖ ≤
      B*Real.exp (-γ*|s|) :=
    (norm_snd_le j.2).trans ((norm_snd_le j).trans hj)
  let Q := fderivWithin ℝ (trineSpatialResidualFeatureMap u.map T) S z-(fderiv ℝ l t).comp dt
  have hQs : Q (1,0) = fderivWithin ℝ (trineSpatialResidualFeatureMap u.map T) S z (1,0) := by
    change fderivWithin ℝ (trineSpatialResidualFeatureMap u.map T) S z (1,0)-
      fderiv ℝ l t 0 = _
    rw [map_zero,sub_zero]
  have hQt : Q (0,1) = fderivWithin ℝ (trineSpatialResidualFeatureMap u.map T) S z (0,1)-(1,0,0) := by
    rw [show Q (0,1) = fderivWithin ℝ (trineSpatialResidualFeatureMap u.map T) S z (0,1)-
      fderiv ℝ l t 1 from rfl,hdl]
    rfl
  have hQ : ‖Q‖ ≤ (2*B)*Real.exp (-γ*|s|) := by
    have h := norm_plane_linearMap_le_directions Q
    change ‖Q‖ ≤ ‖Q (1,0)‖+‖Q (0,1)‖ at h
    rw [hQs,hQt] at h
    exact (h.trans (add_le_add hS hT)).trans_eq (by ring)
  have hNonneg : 0 ≤ B*Real.exp (-γ*|s|) := mul_nonneg hB.le (Real.exp_nonneg _)
  refine ⟨(hValue.trans ?_).trans_lt hSmall,hQ.trans_lt hSmall⟩
  nlinarith only [hNonneg]

end JainFirst.Pairwise.TrineAmbient
