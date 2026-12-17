module

public import JainFirst.Pairwise.TrineSpatialIndexProjectionFrames
public import JainFirst.Pairwise.TrineSpatialMaslovWinding
public import JainFirst.Native.StripAnalysis.TailC1Composition
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame

/-!
# The actual normalized trace projections converge with their first jets

The Gram-read physical axes converge in genuine cylindrical C¹ to the
three axes at the literal compactified corner. An actual longitudinal
plateau of the normalized readout on each boundary leaves only that
decaying Gram coefficient in the tail. The projector is taken on its
exact moving range and limits to the exact trace plane of the end readout.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Q" => ChordInterval × ChordInterval
local notation "Pt" => ℝ × ℝ
local notation "R³" => Fin 3 → ℝ
local notation "Ambient" => Fin 3 → Vec3
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "dι" => mfderiv I₃ Iₐ trineSpatialInclusion
local notation "Feat" => TrineSpatialFeatures
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "edge" j:max => (ite (j = true) chordFinish chordStart : ChordInterval)
local notation "side" out:max => (ite (out = true) chordStart chordFinish : ChordInterval)
local notation "tail" out:max => (ite (out = true) (atBot : Filter ℝ) atTop)
local notation "positiveTail" d:max => (ite (d = true) (atTop : Filter ℝ) atBot)
local notation "B" => trineArcBrane
attribute [local instance] complexEuclideanRealInnerProduct

/-- Literal normalized planes on the two actual end faces, with left/output
when `out = true`. Side order is the original native boundary order. -/
def trineSpatialIndexNormalizedLimitPlanes
    (f : C(Q, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))
    (A : ∀ q : Q, TangentSpace I₃ (f q) ≃L[ℝ] H)
    (hEdge : ∀ (j : Bool) (t : I), f (t, edge j) ∈ (B j).support) (out j : Bool) : Submodule ℝ H :=
  trineSpatialIndexNormalizedCompactTrace f T A hEdge j (side out)

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
  (A : ∀ q : Q, TangentSpace I₃ (u.map q) ≃L[ℝ] H)
  (vel : Bool → Ambient → R³ →L[ℝ] Ambient)
  (hSpan : ∀ (j : Bool) (x : TrineProduct) (v : TangentSpace I₃ x),
    (B j).TangentAt x v → ∃ a : R³, vel j (trineSpatialInclusion x) a = (dι x) v)
  (hVel : ∀ j, ContDiff ℝ ∞ (vel j))

local notation "E" => trineMaslovSpatialReadout u.map T A
local notation "He" => trineMaslovStripSupport u
local notation "L" => trineMaslovNormalizedPlanes u.map T A He
local notation "Qend" => trineSpatialIndexNormalizedLimitPlanes u.map T A He
local notation "K" => trineSpatialIndexedMap u.map

include hSpan hVel in
/-- The two actual normalized orthogonal boundary projectors converge
exponentially, together with their longitudinal derivatives, to the
literal compactified corner tangent planes. The only readout condition on
this tail is its exact physical boundary plateau. -/
theorem exists_trineSpatial_indexNormalizedProjection_tail_C1
    (hCert : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate K i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (out : Bool) {a : TrineProduct} (ha : ∀ t, (if out then output else input).val t = a)
    (j : Bool) (hPlateau : ∀ᶠ s in tail out, E (stripParameter s, edge j) = E (side out, edge j)) :
    ∃ C > (0 : ℝ), ∀ᶠ s in tail out,
      ‖(L j s).starProjection - (Qend out j).starProjection‖ +
      ‖deriv (fun r ↦ (L j r).starProjection) s‖ ≤ C * Real.exp (-γ * |s|) := by
  let ρ (s : ℝ) := Real.exp (-γ * |s|)
  let q₀ : Q := (side out, edge j)
  let a₀ := trineSpatialFeatures u.map T q₀
  let W := trineSpatialIndexTraceFeature u.map T j
  let G (z : Feat) : R³ →L[ℝ] H :=
    (E q₀).toContinuousLinearMap.comp (trineSpatialIndexAxisGram u.map (vel j) z)
  have hc : ContDiffOn ℝ ∞ G (trineSpatialIndexGramDomain u.map) :=
    contDiffOn_const.clm_comp (contDiffOn_trineSpatialIndexAxisGram u.map (vel j) (hVel j))
  have hg (z : Feat) (hz : z ∈ trineSpatialIndexGramDomain u.map) :
      ContDiffAt ℝ ∞ G z :=
    hc.contDiffAt ((isOpen_trineSpatialIndexGramDomain u.map).mem_nhds hz)
  have hga : ContDiffAt ℝ 1 G a₀ :=
    (hg a₀ (trineSpatialFeatures_mem_indexGramDomain u.map T q₀)).of_le (by simp)
  have hρ : Tendsto ρ (tail out) (𝓝 0) := by
    have habs : Tendsto (fun s : ℝ ↦ |s|) (tail out) atTop := by
      cases out
      · exact tendsto_abs_atTop_atTop
      · exact tendsto_abs_atBot_atTop
    exact Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))
  obtain ⟨C, hC, hTail⟩ := exists_trineSpatial_indexTraceFeature_tail_C1 u T hCert hγ hDecay out ha j
  obtain ⟨M, hM, hG⟩ := exists_closedStrip_tail_C1_comp G hga hρ hC hTail
  let F : Pt → R³ →L[ℝ] H := G ∘ W
  let F₀ := G a₀
  have hC1 : ∀ᶠ s in tail out, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ F Floer.closedStrip (s, t) ∧
        ‖F (s, t) - F₀‖ + ‖fderivWithin ℝ F Floer.closedStrip (s, t)‖ ≤ M * ρ s := by
    filter_upwards [hTail, hG] with s hWs hGs
    intro t ht
    have hWm : W (s, t) ∈ trineSpatialIndexGramDomain u.map :=
      trineSpatialFeatures_mem_indexGramDomain u.map T (stripParameter s, edge j)
    exact ⟨((hg _ hWm).differentiableAt (by simp)).comp_differentiableWithinAt
      (s, t) (hWs t ht).1, hGs t ht⟩
  have h₀ := trineSpatialIndexNormalizedAxisFrame_range_and_injective
    u.map T A He vel hSpan j (side out)
  have hF₀ : F₀.range = Qend out j := h₀.1
  have hFI : Injective F₀ := h₀.2
  have hEq : ∀ᶠ s in tail out, L j s = (F (s, (edge j : ℝ))).range := by
    filter_upwards [hPlateau] with s hs
    have hP := (trineSpatialIndexNormalizedAxisFrame_range_and_injective
      u.map T A He vel hSpan j (stripParameter s)).1.trans
      (trineSpatialIndexNormalizedCompactTrace_finite u.map T A He j s)
    have hF : F (s, (edge j : ℝ)) = trineSpatialIndexNormalizedAxisFrame u.map T A vel j (stripParameter s) := by
      change (E q₀).toContinuousLinearMap.comp
        (trineSpatialIndexAxisGram u.map (vel j) (trineSpatialFeatures u.map T (stripParameter s, edge j))) =
        (E (stripParameter s, edge j)).toContinuousLinearMap.comp
          (trineSpatialIndexAxisGram u.map (vel j) (trineSpatialFeatures u.map T (stripParameter s, edge j)))
      rw [hs]
    rw [hF]
    exact hP.symm
  have htail : positiveTail (!out) = tail out := by cases out <;> rfl
  rw [← htail] at hρ hC1 hEq
  obtain ⟨N, hN, hP⟩ := exists_stripPlaneProjection_tail_C1 F F₀ hFI (!out) hρ hM hC1
    (edge j : ℝ) (edge j).property (L j) hEq
  rw [htail] at hP
  have hProj := congrArg (fun U : Submodule ℝ H ↦ U.starProjection) hF₀
  exact ⟨N, hN, by simpa only [hProj] using hP⟩

end JainFirst.Pairwise.TrineAmbient
