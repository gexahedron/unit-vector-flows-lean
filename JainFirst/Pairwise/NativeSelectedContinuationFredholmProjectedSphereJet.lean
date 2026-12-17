module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCertifiedFrame
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmSphereFrameJet
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmTimeJetBound
import all JainFirst.Floer.V4.PairExistence.StripSphereTransport
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.StripDomain

/-! A projected sphere coordinate of the **original** selected solution
has a certified frame jet at the retained rate. This does not pretend the
projection itself is a Floer solution. For the moving case its sphere
coordinates are literally unchanged by the raw inverse shear. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Unconditional.ContinuationData Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "S" => Floer.closedStrip
local notation "side" b => ite (b = true) chordStart chordFinish
local notation "tail" b => ite (b = true) (atBot : Filter ℝ) atTop
local notation "R³" => (Fin 3 → ℝ)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "M₃" => Matrix (Fin 3) ℝ
local notation "rawSphere" => (fun x : UnitSphere ↦ ofLp (x : Vec3))

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

theorem projectedSphere_matrix_fullChordJet
    (u : ContinuationStrip D lower upper input output)
    (out : Bool) (g : C(ChordInterval, M)) {r : ℝ} (hEnd : ContinuationEndJetsAt u out g r)
    (hg : ContMDiffOn 𝓘(ℝ, Point) I ∞ (fun z : Point ↦ g (chordParameter z.2)) S)
    (hFace : ∀ t : ChordInterval, u.map (side out,t) = g t)
    (π : M → UnitSphere) (hπ : ContMDiff I (𝓡 2) ∞ π)
    (v : C(Square, UnitSphere)) (hv : ∀ q : Square, v q = π (u.map q))
    (T : SphereStripTransport v) (hCert : SphereStripCertifiedTails v T.matrix) :
    let a (z : Point) := T.matrix (side out, chordParameter z.2)
    ContDiffOn ℝ ∞ a S ∧
      FullChordJet (stripMap T.matrix) a (tail out) (fun s ↦ Real.exp (-r * |s|)) := by
  let i (x : M) : R³ := rawSphere (π x)
  have hi : ContMDiff I 𝓘(ℝ, R³) ∞ i := contMDiff_unitSphere_raw.comp hπ
  have he : rawSphere ∘ stripMap v = i ∘ stripMap u.map := funext fun _ ↦ congrArg rawSphere (hv _)
  have hFace' : (fun z : Point ↦ rawSphere (v (side out, chordParameter z.2))) =
      fun z : Point ↦ i (g (chordParameter z.2)) := by
    funext z
    exact (congrArg rawSphere (hv _)).trans (congrArg i (hFace _))
  have hg' : ContDiffOn ℝ ∞ (fun z : Point ↦ i (g (chordParameter z.2))) S :=
    (hi.comp_contMDiffOn hg).contDiffOn
  have hRaw : ContDiffOn ℝ ∞ (rawSphere ∘ stripMap v) S :=
    he.symm ▸ (hi.comp_contMDiffOn u.smooth).contDiffOn
  have hLimit : ContDiffOn ℝ ∞ (fun z : Point ↦ rawSphere (v (side out, chordParameter z.2))) S :=
    hFace'.symm ▸ hg'
  have hJet := fullChordJet_of_endJets u out g hEnd i hi hg'
  rw [← he, ← hFace'] at hJet
  obtain ⟨B,hB,hDer⟩ := exists_firstJetBound_timeProfile
    (fun t ↦ rawSphere (v (side out, chordParameter t))) hLimit
  cases out
  · exact hCert.fullChordJet true hRaw hLimit hJet B hB hDer
  · exact hCert.fullChordJet false hRaw hLimit hJet B hB hDer

theorem projectedSphere_frame_fullChordJet
    (u : ContinuationStrip D lower upper input output)
    (out : Bool) (g : C(ChordInterval, M)) {r : ℝ} (hEnd : ContinuationEndJetsAt u out g r)
    (hg : ContMDiffOn 𝓘(ℝ, Point) I ∞ (fun z : Point ↦ g (chordParameter z.2)) S)
    (hFace : ∀ t : ChordInterval, u.map (side out,t) = g t)
    (π : M → UnitSphere) (hπ : ContMDiff I (𝓡 2) ∞ π)
    (v : C(Square, UnitSphere)) (hv : ∀ q : Square, v q = π (u.map q))
    (T : SphereStripTransport v) (hCert : SphereStripCertifiedTails v T.matrix) :
    let F := continuationRetainedCertFrameSphere v T
    let a (z : Point) := F.matrix (side out, chordParameter z.2)
    ContDiffOn ℝ ∞ a S ∧
      FullChordJet (stripMap F.matrix) a (tail out) (fun s ↦ Real.exp (-r * |s|)) := by
  let x := v (stripTransportMidpoint, stripTransportMidpoint)
  let G := continuationRetainedReadRotation x
  let a (t : ℝ) := T.matrix (side out, chordParameter t)
  have hG := contDiff_continuationRetainedReadRotation x
  obtain ⟨ha,hA⟩ := projectedSphere_matrix_fullChordJet u out g hEnd hg hFace π hπ v hv T hCert
  obtain ⟨B,hB,hBound⟩ := exists_firstJetBound_timeProfile a ha
  obtain ⟨C,hC⟩ := (isCompact_range T.matrix.continuous).exists_bound_of_continuousOn (f := id) continuousOn_id
  have hL := hA.comp (T.smooth.differentiableOn (by simp)) (ha.differentiableOn (by simp))
    G hG hB (fun z _ ↦ mem_closedBall_zero_iff.mpr (hC _ (mem_range_self (stripParameter z.1, chordParameter z.2))))
    (fun z _ ↦ mem_closedBall_zero_iff.mpr (hC _ (mem_range_self (side out, chordParameter z.2)))) hBound
  exact ⟨hG.comp_contDiffOn ha,hL⟩


theorem projectedSphere_productFrame_fullChordJet
    {ι : Type} [Fintype ι]
    (u : ContinuationStrip D lower upper input output)
    (out : Bool) (g : C(ChordInterval, M)) {r : ℝ} (hEnd : ContinuationEndJetsAt u out g r)
    (hg : ContMDiffOn 𝓘(ℝ, Point) I ∞ (fun z : Point ↦ g (chordParameter z.2)) S)
    (hFace : ∀ t : ChordInterval, u.map (side out,t) = g t)
    (π : ι → M → UnitSphere) (hπ : ∀ d, ContMDiff I (𝓡 2) ∞ (π d))
    (v : C(Square, ι → UnitSphere)) (hv : ∀ q : Square, ∀ d : ι, v q d = π d (u.map q))
    (T : StripProductTransport v)
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate v d) (T.coords d).matrix) :
    let F := continuationRetainedCertFrameSphereProduct v T
    let a (z : Point) := F.matrix (side out, chordParameter z.2)
    ContDiffOn ℝ ∞ a S ∧
      FullChordJet (stripMap F.matrix) a (tail out) (fun s ↦ Real.exp (-r * |s|)) := by
  let m := T.matrixMap
  let a (t : ℝ) := m (side out, chordParameter t)
  let μ (s : ℝ) := Real.exp (-r * |s|)
  have hD (d : ι) := projectedSphere_matrix_fullChordJet u out g hEnd hg hFace
    (π d) (hπ d) (stripSphereCoordinate v d) (fun q ↦ hv q d) (T.coords d) (hCert d)
  have ha : ContDiffOn ℝ ∞ (fun z : Point ↦ a z.2) S := contDiffOn_pi.2 (fun d ↦ (hD d).1)
  have hJ : FullChordJet (stripMap m) (fun z : Point ↦ a z.2) (tail out) μ :=
    FullChordJet.pi (fun _ ↦ Real.exp_nonneg _) (fun d ↦ (hD d).2)
      (T.matrixMap_smooth.differentiableOn (by simp)) (ha.differentiableOn (by simp))
  let G := continuationRetainedReadProductRotation (v (stripTransportMidpoint, stripTransportMidpoint))
  have hG := contDiff_continuationRetainedReadProductRotation (v (stripTransportMidpoint, stripTransportMidpoint))
  obtain ⟨B,hB,hDer⟩ := exists_firstJetBound_timeProfile a ha
  obtain ⟨C,hC⟩ := (isCompact_range m.continuous).exists_bound_of_continuousOn (f := id) continuousOn_id
  have H := hJ.comp (T.matrixMap_smooth.differentiableOn (by simp)) (ha.differentiableOn (by simp)) G hG hB
    (fun z _ ↦ mem_closedBall_zero_iff.mpr (hC _ (mem_range_self (stripParameter z.1, chordParameter z.2))))
    (fun z _ ↦ mem_closedBall_zero_iff.mpr (hC _ (mem_range_self (side out, chordParameter z.2)))) hDer
  exact ⟨hG.comp_contDiffOn ha,H⟩

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
