module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHTraceProjectorRate
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeRawTrace

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFixedRawTraceProfiles
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmTracePair

/-! Nonnegative-neck extension of the existing FiniteHTraceProjectorRate proof.
The same finite-neck clock, original weight, full transverse width and frozen
physical data are retained. The tail argument only needs 0 ≤ T, so it includes
the original zero-neck member without replacing it by a positive neck.

 The genuine finite-H trace projections of the same raw inverse centre
and the same retained physical chart. No rate of an independently chosen
projection is assumed. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open JainFirst.Unconditional.ContinuationActualIndex
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 ContinuationEndJets ContinuationRemovable JainFirst.Pairwise
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuationMoving
  Pairwise.NativeSelectedContinuationFredholm FiniteHReadoutTransport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Scl" => Floer.closedStrip
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel D))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Endo" => Fibre →L[ℝ] Fibre

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The same actual finite-H trace planes admit smooth real idempotents
with both true frozen ranges and signed first-jet convergence. The raw
side witnesses and planes are precisely those of the retained compact raw
tube; gauge postcomposition leaves this domain unchanged. No new tube,
center, frame, weight or boundary support is selected. -/
theorem finiteH_traceProjectorRate_of_originalSignedJets_nonnegative
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (forward : Bool) {T : ℝ} (hT : 0 ≤ T)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength (T+1) s)
    (τ : C(Square,ℝ)) (hτ : ∀ q, τ q = (1 - (q.2 : ℝ)) * compactClock forward T q.1)
    {form : SmoothTwoForm I Target} {D₀ : ContinuationData form}
    {lower upper : ChordInterval → Set Target} {input output : C(ChordInterval,Target)}
    (u : ContinuationStrip D₀ lower upper input output) {δ : ℝ}
    (hEnd : ContinuationStripFullEndJets u δ)
    (hIn : ∀ t : ChordInterval, input t = input chordStart)
    (hOut : ∀ t : ChordInterval, output t = output chordStart)
    (v : C(Square,Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u.map) z).2) Scl)
    (F : CobordismFixedBoundaryAmbientFrame incl v)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (hv₀ : ∀ s, v (s,chordStart) ∈ range j₀)
    (hv₁ : ∀ s, v (s,chordFinish) ∈ range j₁)
    (planes : Bool → ℝ → Submodule ℝ Fibre)
    (hPlanes : planes = cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁) :
    let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
    let vD : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport vD),
    SphereStripCertifiedTails v₀ T₀.matrix →
    SphereStripCertifiedTails v₁ T₁.matrix →
    (∀ j, SphereStripCertifiedTails (stripSphereCoordinate vD j) (Td.coords j).matrix) →
    (∀ q, F.matrix q = ((ContinuousLinearMap.id ℝ ℂ).prodMap
      (((continuationRetainedCertFrameSphere v₀ T₀).matrix q).prodMap
        ((continuationRetainedCertFrameSphere v₁ T₁).matrix q))).prodMap
      ((continuationRetainedCertFrameSphereProduct vD Td).matrix q)) →
    let Q (d b : Bool) : Submodule ℝ Fibre :=
      if b = true then
        (mfderiv I₁ I j₁ (hv₁ (face d)).choose).range.comap
          (F.frame (face d,chordFinish)).toContinuousLinearMap.toLinearMap
      else
        (mfderiv I₀ I j₀ (hv₀ (face d)).choose).range.comap
          (F.frame (face d,chordStart)).toContinuousLinearMap.toLinearMap
    ∃ rPos rNeg : ℝ, 0 < rPos ∧ 0 < rNeg ∧ δ < rPos ∧ δ < rNeg ∧
      ContinuationEndJetsAt u false input rPos ∧ ContinuationEndJetsAt u true output rNeg ∧
      ∃ (X : Bool → ℝ → Endo) (XE : Bool → Bool → Endo),
        (∀ b, ContDiff ℝ ∞ (X b)) ∧ (∀ b s, (X b s).range = planes b s) ∧
        (∀ d b, (XE d b).range = Q d b) ∧
        (∀ b s w, X b s (X b s w) = X b s w) ∧
        (∀ d b w, XE d b (XE d b w) = XE d b w) ∧
        ∀ d b, ∃ K > (0 : ℝ), ∀ᶠ s in tail d,
          ‖X b s-XE d b‖ + ‖deriv (X b) s‖ ≤ K*Real.exp (-(min rPos rNeg) * |s|) := by
  intro v₀ v₁ vD T₀ T₁ Td hT₀ hT₁ hTd hMat Q
  obtain ⟨rPos,rNeg,hPos,hNeg,hδPos,hδNeg,hJetsPos,hJetsNeg,hJets⟩ :=
    finiteH_fixedRawTraceProfiles_of_originalSignedJets_nonnegative W forward hT c hc τ hτ u
      hEnd hIn hOut v hvRead F T₀ T₁ Td hT₀ hT₁ hTd hMat
  let r := min rPos rNeg
  have hU (d : Bool) : FullChordJet (incl ∘ stripMap v)
      (fun z : Point ↦ incl (v (face d,chordParameter z.2))) (tail d)
      (fun s ↦ Real.exp (-r * |s|)) :=
    (hJets d).2.2.1
  have hFrame (d : Bool) : FullChordJet (stripMap F.matrix)
      (fun z : Point ↦ F.matrix (face d,chordParameter z.2)) (tail d)
      (fun s ↦ Real.exp (-r * |s|)) :=
    (hJets d).2.2.2
  have hv : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap v) Scl :=
    (contMDiff_snd.comp_contMDiffOn (finiteNeckInverseGraph_smooth W forward T u.smooth)).congr
      (fun z hz ↦ hvRead hz)
  obtain ⟨X,XE,hX,hP,hXi,hQ,hXEi,hXRate⟩ :=
    exists_continuationActualTracePair incl j₀ j₁ v F hv₀ hv₁ hv (r := r)
      (fun d ↦ (hJets d).1) (fun d ↦ (hJets d).2.1)
      hU hFrame
  refine ⟨rPos,rNeg,hPos,hNeg,hδPos,hδNeg,hJetsPos,hJetsNeg,
    X,XE,hX,?_,hQ,hXi,hXEi,hXRate⟩
  intro b s
  exact (hP b s).trans ((congrArg (fun p : Bool → ℝ → Submodule ℝ Fibre ↦ p b s) hPlanes).symm)

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_traceProjectorRate_of_originalSignedJets_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_traceProjectorRate_of_originalSignedJets_nonnegative

end JainFirst.Unconditional.ContinuationActualIndexAttachment
