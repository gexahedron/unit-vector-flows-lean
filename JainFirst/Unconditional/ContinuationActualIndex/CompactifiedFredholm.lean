module

public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndGlobal
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndInverse
public import JainFirst.Floer.StripParameterTopology
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Geometry.Symplectic.AlmostComplex.Topology

/-! Exact zero-weight Fredholmness of a normalized native strip with a
compatible compactified principal, fixed symplectic form, and literal
moving trace planes. The two end time structures are read from the
compactified principal itself, not independently supplied models. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer _root_.JainFirst.Pairwise Native.StripAnalysis Native.Slice.Block NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 5200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
local notation "face" b => ite (b = true) chordFinish chordStart
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "Endo" => V →L[ℝ] V
local notation "Jet" => V × V × V
local notation "Planes" => Bool → ℝ → Submodule ℝ V

def continuationIndexCompactifiedPoint : C(Point, Square) :=
  ⟨fun z ↦ (stripParameter z.1, chordParameter z.2),
    (continuous_stripParameter.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)⟩

omit [FiniteDimensional ℝ V] in
private theorem end_uniform_of_compactSquare (f : C(Square, Endo)) (b : Bool)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in tail b, ∀ t : ℝ,
      ‖f (stripParameter s,chordParameter t) - f (face b,chordParameter t)‖ ≤ ε := by
  have hs : Tendsto stripParameter (tail b) (𝓝 (face b)) := by
    cases b
    · exact stripParameter_tendsto_atBot
    · exact stripParameter_tendsto_atTop
  have hUni : UniformContinuousOn f (univ : Set Square) :=
    isCompact_univ.uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨a,ha,hClose⟩ := Metric.uniformContinuousOn_iff.mp hUni ε hε
  filter_upwards [(Metric.tendsto_nhds.1 hs) a ha] with s hsa
  intro t
  have hPair : dist (stripParameter s,chordParameter t) (face b,chordParameter t) < a := by
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hsa
  have h := hClose _ (mem_univ _) _ (mem_univ _) hPair
  exact by simpa only [dist_eq_norm] using h.le

private theorem exists_coreTransverseModel
    (σ : SymplecticForm V) (J : AlmostComplexStructure V)
    (L : Submodule ℝ V) (hJ : σ.Compatible J) (hL : σ.IsLagrangian L) :
    ∃ c : StripTransverseModel V,
      (stripConstantPrincipal (c.principal 0) 0 c.planes 4).IsInvertible := by
  let e := J.linearEquiv
  have he (v w : V) : (σ.transport e) v w = σ v w := by
    rw [SymplecticForm.transport_apply, ← hJ.invariant_apply (e.symm v) (e.symm w)]
    change σ (e (e.symm v)) (e (e.symm w)) = _
    rw [e.apply_symm_apply,e.apply_symm_apply]
  have hσ : σ.transport e = σ := by
    apply SymplecticForm.toBilinForm_injective
    ext v w
    exact he v w
  have hL' : σ.IsLagrangian (L.map J.toLinearMap) := by
    have H := hL.map_transport (e := e)
    rw [hσ] at H
    exact H
  have hTrans := hL.isIsotropic.disjoint_map_of_tames hJ.tames
  let c : StripTransverseModel V := ⟨σ,J,L,L.map J.toLinearMap,hJ,hL,hL',hTrans⟩
  obtain ⟨ε,hε,hInv⟩ := exists_smallWeight_stripConstantPrincipal_isInvertible hJ hL hL' hTrans
  exact ⟨c,hInv 0 (by simpa using hε)⟩

/-- The compactified normalized principal supplies both time paths.
Transversality of the exact limiting planes constructs their zero-weight
inverses for the whole compatible family, without new spectral choices. -/
theorem normalizedCompactifiedStrip_isFredholm_zero
    (σ : SymplecticForm V) (J : C(Square, AlmostComplexStructure V))
    (hComp : ∀ q, σ.Compatible (J q))
    (P : Planes) (hLag : ∀ b s, σ.IsLagrangian (P b s))
    (Proj : Bool → ℝ → Endo) (Q : Bool → Bool → Submodule ℝ V)
    (ProjEnd : Bool → Bool → Endo)
    (hP : ∀ b s, (Proj b s).range = P b s)
    (hQ : ∀ d b, (ProjEnd d b).range = Q d b)
    (hProjIdem : ∀ b s v, Proj b s (Proj b s v) = Proj b s v)
    (hQi : ∀ d b v, ProjEnd d b (ProjEnd d b v) = ProjEnd d b v)
    (hProj : ∀ b, ContDiff ℝ ∞ (Proj b))
    (hQLag : ∀ d b, σ.IsLagrangian (Q d b))
    (hQTrans : ∀ d, Disjoint (Q d false) (Q d true))
    {r : ℝ} (hr : 0 < r)
    (hRate : ∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
      ‖Proj b s - ProjEnd d b‖ + ‖deriv (Proj b) s‖ ≤ C * Real.exp (-r * |s|))
    (S : Point → Endo) (hS : ContinuousOn S openStrip)
    (hSd : ∃ C ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖S z‖ ≤ C * Real.exp (-r * |z.1|))
    (M : Lp (Jet →L[ℝ] V) ∞ ν)
    (hJs : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint)) closedStrip)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q =
      q.2.1 + stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint) z q.2.2 + S z q.1) :
    (stripJetOperator 0 P 4 M).IsFredholm := by
  let f : C(Square, Endo) :=
    ⟨fun q ↦ (J q).toLinearMap.toContinuousLinearMap,
      AlmostComplexStructure.isEmbedding_toContinuousLinearMap.continuous.comp J.continuous⟩
  let Je (b : Bool) (t : ℝ) := J (face b, chordParameter t)
  let Jp := stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint)
  have hBound : ∀ q : Square, ‖f q‖ ≤ ‖f‖ := fun q ↦ f.norm_coe_le_norm q
  have hF (d : Bool) : Nonempty (CobordismFixedBoundaryTimeEndFrame d 0 r P Jp) := by
    have hEc : Continuous (fun t ↦ ((Je d t).toLinearMap.toContinuousLinearMap)) :=
      f.continuous.comp (continuous_const.prodMk continuous_projIcc)
    obtain ⟨M₀,hM₀,ε,hε,hInv⟩ := exists_cobordismFixedBoundary_timeEndInvertible σ (Je d)
      (fun t _ ↦ hComp (face d,chordParameter t)) hEc.continuousOn
      (hQLag d false) (hQLag d true) (hQTrans d)
    let Qd (b : Bool) (_ : ℝ) := Q d b
    have hQd : (fun b (_ : ℝ) ↦ if b = true then Q d true else Q d false) = Qd := by
      funext b s
      cases b <;> rfl
    have hInv₀ : (stripJetOperator 0 Qd 4 M₀).IsInvertible := hQd ▸ hInv 0 (by simpa using hε)
    have hj : Continuous Jp := f.continuous.comp continuationIndexCompactifiedPoint.continuous
    let JeP : Point → Endo := fun z ↦ f (face d, chordParameter z.2)
    obtain ⟨F,_⟩ := exists_cobordismFixedBoundary_timeEndFrame d 0 hr P Qd Jp JeP
      Proj (ProjEnd d) hP (fun b _ ↦ hQ d b) hProjIdem (hQi d) hProj (hRate d)
      hj.continuousOn (hEc.comp continuous_snd).continuousOn
      ⟨‖f‖, norm_nonneg f, fun z _ ↦ hBound (continuationIndexCompactifiedPoint z)⟩
      ⟨‖f‖, norm_nonneg f, fun z _ ↦ hBound (face d,chordParameter z.2)⟩
      (fun η hη ↦ (end_uniform_of_compactSquare f d hη).mono fun s hs t _ ↦ hs t)
      M₀ hM₀ hInv₀
    exact ⟨F⟩
  let H (d : Bool) := Classical.choice (hF d)
  obtain ⟨c,hCore⟩ := exists_coreTransverseModel σ (J (continuationIndexCompactifiedPoint (0,0)))
    (P false 0) (hComp _) (hLag false 0)
  exact cobordismFixedBoundary_timeEnd_isFredholm_of_frames 0 le_rfl c σ
    (P false 0) (hLag false 0) P (J ∘ continuationIndexCompactifiedPoint) S hJs
    (fun z _ ↦ hComp (continuationIndexCompactifiedPoint z)) hLag Proj hProj hP M hM
    ⟨‖f‖,norm_nonneg f,fun z _ ↦ hBound (continuationIndexCompactifiedPoint z)⟩
    hS hr hSd H hCore

end JainFirst.Unconditional.ContinuationActualIndex

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.normalizedCompactifiedStrip_isFredholm_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.normalizedCompactifiedStrip_isFredholm_zero
