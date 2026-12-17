module

public import JainFirst.Pairwise.CobordismFixedBoundaryTraceIdempotent
public import JainFirst.Pairwise.CobordismFixedBoundaryFrameMatrixProfile
public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndProfiles
import JainFirst.Pairwise.CobordismFixedBoundaryGlobalReadout
import JainFirst.Native.StripAnalysis.StripPlaneProjectionTails
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Quantitative physical convergence of both actual boundary projectors

The compactified centre and its actual frame have a quantitative physical
first jet. Applying the same smooth idempotent readout on the compact
feature closure transfers that rate to the real boundary tangent
projection, with no input projector decay or assumed frame rotation.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer
open Floer.V4 (stripTransportMidpoint)
open Native.StripAnalysis (hasDerivAt_closedStrip_horizontal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => closedStrip
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
local notation "mid" => stripTransportMidpoint

variable {E W B H H' M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ B H'} [J.Boundaryless]
  [MetricSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

local instance : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional

/-- The selected fixed side has an exact smooth real tangent projection at
all finite points, and the same projection at each genuine limiting chord.
The true longitudinal first derivative converges at the already-established
ambient/frame rate. -/
theorem exists_cobordismFixedBoundary_traceProjection_exp_limit
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (j : SmoothEmbedding J I ∞ N M)
    (u : C(Square, M)) (F : CobordismFixedBoundaryAmbientFrame i u) (t : ChordInterval)
    (hTrace : ∀ s, u (s, t) ∈ range j)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) S)
    {r : ℝ} (hr : 0 < r)
    (huEnd : ∀ positive τ, u (side positive, τ) = u (side positive, mid))
    (hRead : ∀ positive, CobordismFixedBoundaryEndReadoutJets I (stripMap u)
      (u (side positive, mid)) (!positive) r)
    (hMatrix : ∀ positive, CobordismFixedBoundaryMatrixProfile F.matrix positive (fun s ↦ Real.exp (-r * |s|))) :
    ∃ (Proj : ℝ → E →L[ℝ] E) (ProjEnd : Bool → E →L[ℝ] E),
      ContDiff ℝ ∞ Proj ∧
      (∀ s x (_ : j x = u (stripParameter s,t)),
        let P := (mfderiv J I j x).range.comap (F.frame (stripParameter s,t)).toContinuousLinearMap.toLinearMap
        (Proj s).range = P ∧ ∀ v ∈ P, Proj s v = v) ∧
      (∀ positive x (_ : j x = u (side positive,t)),
        let P := (mfderiv J I j x).range.comap (F.frame (side positive,t)).toContinuousLinearMap.toLinearMap
        (ProjEnd positive).range = P ∧ ∀ v ∈ P, ProjEnd positive v = v) ∧
      (∀ positive, ∃ C > (0 : ℝ), ∀ᶠ s in tail positive,
        ‖Proj s - ProjEnd positive‖ + ‖deriv Proj s‖ ≤ C * Real.exp (-r * |s|)) := by
  obtain ⟨ρ, hρ, hExactRange⟩ := exists_cobordismFixedBoundary_traceProjectionReadout i j u F t hTrace
  let X : C(Square, W) := ⟨i ∘ u, i.contMDiff.continuous.comp u.continuous⟩
  let feature := X.prodMk F.matrix
  let K := range feature
  let Ω : Set (W × (E →L[ℝ] W)) := {p | Injective p.2}
  have hK : IsCompact K := isCompact_range feature.continuous
  have hΩ : IsOpen Ω := isOpen_cobordismFixedBoundary_injectiveOperator.preimage continuous_snd
  have hKΩ : K ⊆ Ω := by
    rintro _ ⟨q, rfl⟩
    change Injective (F.matrix q)
    intro a b hab
    apply (F.frame q).injective
    apply i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (u q)
    exact (F.matrix_eq q a).symm.trans (hab.trans (F.matrix_eq q b))
  let g := cobordismFixedBoundary_traceProjectionReadout (E := E) ρ
  obtain ⟨χ, hχ, _, hPlateau, _, hχsupp⟩ := hK.exists_contDiff_cutoff hΩ hKΩ
  let G (p : W × (E →L[ℝ] W)) := χ p • g p
  have hG : ContDiff ℝ ∞ G :=
    (contDiffOn_cobordismFixedBoundary_traceProjectionReadout ρ hρ).contDiff_smul_of_tsupport_subset
      hΩ hχ.contDiffOn hχsupp
  have hReadout (q : Square) : G (feature q) = g (feature q) := by
    change χ (feature q) • g (feature q) = _
    rw [show χ (feature q) = 1 from interior_subset (hPlateau (mem_range_self q)), one_smul]
  let Pmap : C(Square, E →L[ℝ] E) := (⟨G, hG.continuous⟩ : C(_, _)).comp feature
  have hX : ContDiffOn ℝ ∞ (stripMap X) S := (i.contMDiff.comp_contMDiffOn hu).contDiffOn
  have hPmap : ContDiffOn ℝ ∞ (stripMap Pmap) S :=
    hG.comp_contDiffOn (hX.prodMk F.matrix_smooth)
  have hXP (positive : Bool) :
      CobordismFixedBoundaryMatrixProfile X positive (fun s ↦ Real.exp (-r * |s|)) := by
    refine ⟨fun τ ↦ congrArg i (huEnd positive τ), ?_⟩
    obtain ⟨C, hC, h⟩ := (hRead positive).firstJet i i.contMDiff hu
    refine ⟨C, hC, ?_⟩
    cases positive <;> exact h.mono (fun _ hs a ha ↦ (hs a ha).2)
  have hProf (positive : Bool) :
      CobordismFixedBoundaryMatrixProfile Pmap positive (fun s ↦ Real.exp (-r * |s|)) :=
    ((hXP positive).prodMk (hMatrix positive) hX F.matrix_smooth).comp
      (hX.prodMk F.matrix_smooth) G hG (cobordismFixedBoundary_exponentialMatrixRate_tendsto hr positive)
  let Proj (s : ℝ) := Pmap (stripParameter s, t)
  let ProjEnd (positive : Bool) := Pmap (side positive, mid)
  have ht (s : ℝ) : (s, (t : ℝ)) ∈ S := t.property
  have hProj (s : ℝ) : Proj s = stripMap Pmap (s, (t : ℝ)) := by
    change Pmap (stripParameter s, t) = Pmap (stripParameter s, chordParameter (t : ℝ))
    rw [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property]
  have hProjc : ContDiff ℝ ∞ Proj := by
    rw [show Proj = fun s : ℝ ↦ stripMap Pmap (s, (t : ℝ)) from funext hProj, ← contDiffOn_univ]
    exact hPmap.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun s _ ↦ ht s)
  refine ⟨Proj, ProjEnd, hProjc, ?_, ?_, ?_⟩
  · intro s x hx
    change let P := _; (Pmap (stripParameter s,t)).range = P ∧ ∀ v ∈ P, Pmap (stripParameter s,t) v = v
    have H := hExactRange (stripParameter s) x hx
    have HE : Pmap (stripParameter s,t) =
        cobordismFixedBoundary_traceProjectionReadout ρ (i (u (stripParameter s,t)), F.matrix (stripParameter s,t)) :=
      hReadout (stripParameter s,t)
    rw [HE]
    exact H
  · intro b x hx
    have HE : ProjEnd b =
        cobordismFixedBoundary_traceProjectionReadout ρ (i (u (side b,t)), F.matrix (side b,t)) :=
      ((hProf b).1 t).symm.trans (hReadout (side b,t))
    rw [HE]
    exact hExactRange (side b) x hx
  · intro b
    obtain ⟨C, hC, hE⟩ := (hProf b).2
    refine ⟨C, hC, ?_⟩
    filter_upwards [hE] with s hs
    have hd := hasDerivAt_closedStrip_horizontal t.property
      ((hPmap.differentiableOn (by simp)) (s, (t : ℝ)) (ht s))
    rw [← show Proj = fun s : ℝ ↦ stripMap Pmap (s, (t : ℝ)) from funext hProj] at hd
    refine (add_le_add (by rw [hProj]) ?_).trans (hs _ t.property)
    rw [hd.deriv]
    exact ((fderivWithin ℝ (stripMap Pmap) S (s, (t : ℝ))).le_opNorm ((1 : ℝ), (0 : ℝ))).trans_eq
      (by simp [Prod.norm_def])

end JainFirst.Pairwise
