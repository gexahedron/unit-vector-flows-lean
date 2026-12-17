module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFullChordJet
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

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer
open Floer.V4 (stripTransportMidpoint)
open Native.StripAnalysis (hasDerivAt_closedStrip_horizontal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Floer.closedStrip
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
theorem exists_continuation_traceProjection_fullChord_limit
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (j : SmoothEmbedding J I ∞ N M)
    (u : C(Square, M)) (F : CobordismFixedBoundaryAmbientFrame i u) (t : ChordInterval)
    (hTrace : ∀ s, u (s, t) ∈ range j)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) S)
    {r : ℝ}
    (huEnd : ∀ positive, ContDiffOn ℝ ∞
      (fun z : Point ↦ i (u (side positive, chordParameter z.2))) S)
    (hFrameEnd : ∀ positive, ContDiffOn ℝ ∞
      (fun z : Point ↦ F.matrix (side positive, chordParameter z.2)) S)
    (hRead : ∀ positive, FullChordJet (i ∘ stripMap u)
      (fun z : Point ↦ i (u (side positive, chordParameter z.2)))
      (tail positive) (fun s ↦ Real.exp (-r * |s|)))
    (hMatrix : ∀ positive, FullChordJet (stripMap F.matrix)
      (fun z : Point ↦ F.matrix (side positive, chordParameter z.2))
      (tail positive) (fun s ↦ Real.exp (-r * |s|)))
    (hB : ∀ positive, ∃ B ≥ 0, ∀ z ∈ S, ‖fderivWithin ℝ
      (fun w : Point ↦ (i (u (side positive, chordParameter w.2)),
        F.matrix (side positive, chordParameter w.2))) S z‖ ≤ B) :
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
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  have hProf (positive : Bool) : FullChordJet (stripMap Pmap)
      (fun z : Point ↦ Pmap (side positive, chordParameter z.2))
      (tail positive) (fun s ↦ Real.exp (-r * |s|)) := by
    obtain ⟨B, hB₀, hB'⟩ := hB positive
    have H := (hRead positive).prodMk (hMatrix positive)
      (hX.differentiableOn (by simp)) ((huEnd positive).differentiableOn (by simp))
      (F.matrix_smooth.differentiableOn (by simp)) ((hFrameEnd positive).differentiableOn (by simp))
    exact H.comp ((hX.prodMk F.matrix_smooth).differentiableOn (by simp))
      (((huEnd positive).prodMk (hFrameEnd positive)).differentiableOn (by simp))
      G hG hB₀
      (fun z _ ↦ mem_closedBall_zero_iff.mpr (hC₀ _ (mem_range_self (stripParameter z.1, chordParameter z.2))))
      (fun z _ ↦ mem_closedBall_zero_iff.mpr (hC₀ _ (mem_range_self (side positive, chordParameter z.2))))
      hB'
  let Proj (s : ℝ) := Pmap (stripParameter s, t)
  let ProjEnd (positive : Bool) := Pmap (side positive, t)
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
      hReadout (side b,t)
    rw [HE]
    exact hExactRange (side b) x hx
  · intro b
    obtain ⟨C, hC, hE⟩ := hProf b
    refine ⟨C, hC, ?_⟩
    filter_upwards [hE] with s hs
    let a : Point → (E →L[ℝ] E) := fun z ↦ Pmap (side b, chordParameter z.2)
    have hEndSmooth : ContDiffOn ℝ ∞ a S :=
      hG.comp_contDiffOn ((huEnd b).prodMk (hFrameEnd b))
    have hd := hasDerivAt_closedStrip_horizontal t.property
      ((hPmap.differentiableOn (by simp)) (s, (t : ℝ)) (ht s))
    have hda := hasDerivAt_closedStrip_horizontal t.property
      ((hEndSmooth.differentiableOn (by simp)) (s, (t : ℝ)) (ht s))
    have har : (fun s : ℝ ↦ a (s, (t : ℝ))) = fun _ ↦ ProjEnd b := by
      funext s
      change Pmap (side b, chordParameter (t : ℝ)) = _
      rw [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property]
    rw [har] at hda
    have hdaz : fderivWithin ℝ a S (s, (t : ℝ)) (1, 0) = 0 :=
      hda.unique (hasDerivAt_const s (ProjEnd b))
    rw [← show Proj = fun s : ℝ ↦ stripMap Pmap (s, (t : ℝ)) from funext hProj] at hd
    have hEval : a (s, (t : ℝ)) = ProjEnd b := congrFun har s
    have H := hs (t : ℝ) t.property
    change ‖stripMap Pmap (s, (t : ℝ)) - a (s, (t : ℝ))‖ +
      ‖fderivWithin ℝ (stripMap Pmap) S (s, (t : ℝ)) -
        fderivWithin ℝ a S (s, (t : ℝ))‖ ≤ C * Real.exp (-r * |s|) at H
    rw [hEval, ← hProj] at H
    refine (add_le_add le_rfl ?_).trans H
    rw [hd.deriv, ← sub_zero (fderivWithin ℝ (stripMap Pmap) S (s, (t : ℝ)) (1, 0)), ← hdaz]
    exact ((fderivWithin ℝ (stripMap Pmap) S (s, (t : ℝ)) -
      fderivWithin ℝ a S (s, (t : ℝ))).le_opNorm ((1 : ℝ), (0 : ℝ))).trans_eq
      (by simp [Prod.norm_def])

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
