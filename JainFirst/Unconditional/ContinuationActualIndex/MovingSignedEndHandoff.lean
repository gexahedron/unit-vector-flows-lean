module

public import JainFirst.Unconditional.ContinuationActualIndex.MovingStationaryGapReadback
public import JainFirst.Unconditional.ContinuationActualIndex.MovingStationarySpecSmooth
public import JainFirst.Unconditional.ContinuationData.PerturbationCore
import JainFirst.Unconditional.ContinuationActualIndex.PhysicalFrozenVerticalFrameMatrix
import JainFirst.Unconditional.ContinuationActualIndex.SelectedActualSplicedState

/-! Signed-end handoff at the actual retained moving continuation. The
projectors here are the ones read from the original raw chart; the
two associated chord spectra remain in their retained norms and gaps. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace NativeInterface NativeInterface.V2 StripGluing
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Unconditional.ContinuationActualIndex JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Square" => ChordInterval × ChordInterval
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "Endo" => (Fibre →L[ℝ] Fibre)
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "edgeTime" b:max => ite (b = true) chordFinish chordStart
local notation "edge" b:max => ite (b = true) (1 : ℝ) 0
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot

/-- Keep the original moving chart projectors and read the actual signed
spectral tests in its fixed physical end frames. The negative end uses
the original output chord of `Pminus`, the positive end the original input
chord of `Pplus`; neither the chords, the projectors nor the gaps are chosen
by this handoff. The input tangent readback is the raw chart boundary
readout at each physical edge, before applying the compensating shear. -/
theorem retainedMovingSignedEnds_of_actualTraceProjectors
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
    {D₀ : ContinuationData ωE} {Pminus Pplus : StripData ωE} {O K : Set Target}
    {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {a₀ : JainFirst.Analysis.HilbertParameters}
    {lo hi : ChordInterval → Set Target} {input output : C(ChordInterval,Target)}
    (u : ContinuationStrip (family.data a₀) lo hi input output)
    (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u.map))
    (B : Bool → Bool → BraneData I Target)
    (g : ∀ d : Bool, Chord (if d = true then Pplus else Pminus) (B d false).support (B d true).support)
    (hChord : ∀ d t, u.map (face d,t) = (g d).val t)
    {δ r : ℝ} (gap : Bool → ℝ)
    (hWeight : ∀ d, AdmissibleWeight δ (gap d))
    (hSpectra : ∀ d, EndSpectralRealization (if d = true then Pplus else Pminus)
      (B d false) (B d true) (fun _ x ↦ x) (g d) (gap d))
    (planes : Bool → ℝ → Submodule ℝ Fibre)
    (Proj : Bool → ℝ → Endo) (ProjEnd : Bool → Bool → Endo)
    (hProj : ∀ b, ContDiff ℝ ∞ (Proj b))
    (hPrange : ∀ b s, (Proj b s).range = planes b s)
    (hProjId : ∀ b s w, Proj b s (Proj b s w) = Proj b s w)
    (hEndId : ∀ d b w, ProjEnd d b (ProjEnd d b w) = ProjEnd d b w)
    (hRate : ∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
      ‖Proj b s - ProjEnd d b‖ + ‖deriv (Proj b) s‖ ≤ C * Real.exp (-r * |s|))
    (hTraceEnd : ∀ d b w, w ∈ (ProjEnd d b).range ↔
      (B d b).TangentAt (u.map (face d,edgeTime b))
        (retainedMovingPhysicalVerticalFrame W forward u.map F (face d,edgeTime b) w))
    (ψ : Bool → PartialDiffeomorph I 𝓘(ℝ,Fibre) Target Fibre ∞)
    (hψ : ∀ d, u.map (face d,chordStart) ∈ (ψ d).source) :
    let v := planarGaugePullbackCenter W forward u.map
    let vₚ : C(Square,ℂ) := ⟨fun a ↦ (v a).1.1,v.continuous.fst.fst⟩
    let v₀ : C(Square,UnitSphere) := ⟨fun a ↦ (v a).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun a ↦ (v a).1.2.2,v.continuous.fst.snd.snd⟩
    let vD : C(Square,D → UnitSphere) := ⟨fun a ↦ (v a).2,v.continuous.snd⟩
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport vD),
    (∀ j, SphereStripCertifiedTails (stripSphereCoordinate vD j) (Td.coords j).matrix) →
    (∀ a, F.matrix a = (mixedStageCobordismRelativeProductRotationFrame D vₚ v₀ v₁ vD T₀ T₁ Td).matrix a) →
    let x (d : Bool) := u.map (face d,chordStart)
    let E (d : Bool) := retainedMovingPhysicalVerticalFrame W forward u.map F (face d,chordStart)
    let κ (d : Bool) := movingBoundaryClock forward (face d)
    let gain (d : Bool) := κ d * selectedPlanarProfileDerivative W
      (planarGaugeMotion W (-κ d) (x d)).1.1
    let Q (d b : Bool) := (ProjEnd d b).range
    let Jspec (d : Bool) (t : ℝ) :=
      ((ContinuationData.ofStripData (if d = true then Pplus else Pminus)).targetStructure (0,t) (x d)).transport
        (E d).symm.toLinearEquiv
    (∀ b, ContDiff ℝ ∞ (Proj b)) ∧
    (∀ b s, (Proj b s).range = planes b s) ∧ (∀ d b, (ProjEnd d b).range = Q d b) ∧
    (∀ b s w, Proj b s (Proj b s w) = Proj b s w) ∧
    (∀ d b w, ProjEnd d b (ProjEnd d b w) = ProjEnd d b w) ∧
    (∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
      ‖Proj b s - ProjEnd d b‖ + ‖deriv (Proj b) s‖ ≤ C * Real.exp (-r * |s|)) ∧
    (∀ d b w, w ∈ continuationIndexNormalizedEndPlanes Q gain d b ↔
      (B d b).TangentAt (x d) (E d w)) ∧
    (∀ d, ContDiffOn ℝ ∞ (fun t ↦ (Jspec d t).toLinearMap.toContinuousLinearMap) Width) ∧
    0 ≤ δ ∧ (∀ d, δ < gap d) ∧
    (let _ : CompleteSpace Fibre := FiniteDimensional.completeSpace ℝ Fibre
      ∀ d a, |a| < gap d → TransverseChordPlanes (shiftGenerator (Jspec d) a)
        (continuationIndexNormalizedEndPlanes Q gain d false)
        (continuationIndexNormalizedEndPlanes Q gain d true)) := by
  intro v vₚ v₀ v₁ vD T₀ T₁ Td hCert hMatrix x E κ gain Q Jspec
  have hStationary (d : Bool) (t : ChordInterval) : u.map (face d,t) = x d := by
    have hc := (hSpectra d).1 (t : ℝ) t.property
    rw [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property] at hc
    exact (hChord d t).trans (hc.trans (hChord d chordStart).symm)
  have hNorm (d b : Bool) (w : Fibre) :
      w ∈ continuationIndexNormalizedEndPlanes Q gain d b ↔
      (B d b).TangentAt (x d) (E d w) := by
    let t : ChordInterval := edgeTime b
    let S := continuationIndexFibreShear (D := D) ((edge b) * gain d)
    change S w ∈ (ProjEnd d b).range ↔ _
    have ht : (t : ℝ) = edge b := by cases b <;> rfl
    have H := retainedMovingPhysicalVerticalFrame_comp_shear_of_exactMatrix W forward d u.map F
      (x d) (hStationary d) t w T₀ T₁ Td hCert hMatrix
    change (retainedMovingPhysicalVerticalFrame W forward u.map F (face d,t)
      (continuationIndexFibreShear ((t : ℝ) * gain d) w) : Fibre) = E d w at H
    rw [ht] at H
    exact (hTraceEnd d b (S w)).trans
      (congrArg₂ (fun (y : Target) (q : Fibre) ↦ (B d b).TangentAt y q)
        (hStationary d t) H).to_iff
  have hSmooth (d : Bool) :
      ContDiff ℝ ∞ (fun t ↦ (Jspec d t).toLinearMap.toContinuousLinearMap) :=
    stationaryEndFixedFrame_spec_contDiff (if d = true then Pplus else Pminus) (x d) (E d)
      (ψ d) (hψ d)
  refine ⟨hProj,hPrange,fun _ _ ↦ rfl,hProjId,hEndId,hRate,hNorm,
    fun d ↦ (hSmooth d).contDiffOn,(hWeight false).1.le,fun d ↦ (hWeight d).2,?_⟩
  dsimp only
  let : CompleteSpace Fibre := FiniteDimensional.completeSpace ℝ Fibre
  intro d a ha
  exact retainedMovingStationaryEnd_signedTests_of_originalSpectra W forward d u.map F
    (if d = true then Pplus else Pminus) (g d) (B d false) (B d true)
    (hSpectra d) (hChord d chordStart)
    (continuationIndexNormalizedEndPlanes Q gain d false)
    (continuationIndexNormalizedEndPlanes Q gain d true)
    (fun a' ↦ (hSmooth d).continuous.const_smul (-a'))
    (fun w hw ↦ (hNorm d false w).1 hw) (fun w hw ↦ (hNorm d true w).1 hw) a ha

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingSignedEnds_of_actualTraceProjectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedMovingSignedEnds_of_actualTraceProjectors

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
