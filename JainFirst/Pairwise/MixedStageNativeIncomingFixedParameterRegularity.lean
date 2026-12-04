module

public import JainFirst.Pairwise.MixedStageNativeIncomingGraphClearJointAtlas
public import JainFirst.Pairwise.CobordismFixedBoundaryFullAmbientNorm
public import JainFirst.Pairwise.CobordismFixedBoundaryRecoveredRegularityLabels
public import JainFirst.Pairwise.CobordismFixedBoundaryOrderedEndRegularityCover
import JainFirst.Analysis.SeparableHilbertParameters

/-! The proper-phase incoming window and physical Fredholm atlas use
one selected compatible family, one positive weight interval and a fixed regular parameter for all selected cross-incoming strips. -/

public noncomputable section

open Bundle CategoryTheory Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace SphereCylinder EdgeCircleLift NativeInterface.V2
open Native.StripAnalysis JainFirst.Analysis JainFirst.Native.Slice.Block.F3

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "actualInclusion" D:max => cobordismFixedBoundary_fullAmbientInclusion D

local instance nativeIncomingFixedParameterExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))



local notation "planes[" j₀ "," j₁ "," m "," fr "," h₀ "," h₁ "]" =>
  cobordismFixedBoundaryTracePlanes j₀ j₁ m fr h₀ h₁

local notation "Λ" => HilbertParameters
local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Wₘ" D:max => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))

private structure IncomingStratum
    {L₀ L₁ : Set (Xₘ D)} (family : Λ → StripData (nativeForm D))
    (endpoints : (Xₘ D) × (Xₘ D)) (height : ℝ) where
  param : Λ
  left : HamiltonianChord (family param) L₀ L₁
  right : HamiltonianChord (family param) L₀ L₁
  strip : Strip (family param) left right
  left_eq : left.val chordStart = endpoints.1
  right_eq : right.val chordStart = endpoints.2
  cross : ((left.val chordStart).1.1.im = 0 ∧ (right.val chordStart).1.1.im = height) ∨
    ((right.val chordStart).1.1.im = 0 ∧ (left.val chordStart).1.1.im = height)

/-- The selected graph-clear family admits a dense Gδ set of fixed
parameters regular for every actual cross-incoming strip in the same
positive weighted domain. The upper time collar is not inferred. -/
theorem exists_mixedStage_nativeIncoming_denseCrossRegularParameters
    {R : ℝ} (hR : 0 < R) (window : NativeCylindricalTestWindow hR)
    {a : ℝ} (ha₀ : 0 ≤ a) (ha : a < 1)
    (P' : Set (Pair × (D → UnitSphere))) (rest : Set (D → UnitSphere))
    (hRange₀ : range j₀ = cobordismFixedBoundaryLower window.incomingProfile P')
    (hRange₁ : range j₁ = cobordismFixedBoundaryUpper hR rest)
    (hL₀ : (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic D)).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic D)).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (normalize : Wₘ D → Xₘ D) {U : Set (Wₘ D)} (hU : IsOpen U)
    (hiClosed : IsClosedEmbedding (actualInclusion D))
    (hN : ContMDiffOn 𝓘(ℝ, Wₘ D) (Iₘ D) ∞ normalize U)
    (hdom : MapsTo (actualInclusion D) univ U) (hleft : LeftInverse normalize (actualInclusion D))
    (base : StripData (nativeForm D)) (hZero : ∀ t x, base.hamiltonian (t,x) = 0)
    {E₀ : Type} [Finite E₀]
    (p : E₀ → N₀) (q : E₀ → N₁) (hx : ∀ e, j₀ (p e) = j₁ (q e))
    (hTrans : ∀ e, IsCompl (mfderiv I₀ (Iₘ D) j₀ (p e)).range (mfderiv I₁ (Iₘ D) j₁ (q e)).range)
    (hCover : ∀ (A : StripData (nativeForm D)), (∀ t x, A.hamiltonian (t,x) = 0) →
      ∀ g : HamiltonianChord A (cobordismFixedBoundaryLower window.incomingProfile P')
        (cobordismFixedBoundaryUpper hR rest), ∃ e : E₀, j₀ (p e) = g.val chordStart) :
    let O := cobordismFixedBoundary_upperGraphClearWindow (D → UnitSphere) window.C window.B window.H a
    ∃ (family : Λ → StripData (nativeForm D)) (r : ℝ) (η : ℝ), 0 < r ∧ 0 < η ∧ η ≤ r ∧
      (∀ k, (family k).hamiltonian = base.hamiltonian) ∧
      JointStripComplexSmooth (fun k ↦ (family k).complexStructure) ∧
      (∀ k z, (k = 0 ∨ z ∉ O) →
        (family k).complexStructure.tangentEndomorphism z = base.complexStructure.tangentEndomorphism z) ∧
      (∀ k x, (family k).complexStructure.tangentEndomorphism (0,x) =
        base.complexStructure.tangentEndomorphism (0,x) ∧
        (family k).complexStructure.tangentEndomorphism (1,x) =
          base.complexStructure.tangentEndomorphism (1,x)) ∧
      (∀ z : ℝ × Xₘ D, z.2.1.1.im = window.incomingProfile z.2.1.1.re → z ∉ closure O) ∧
      ∀ δ : ℝ, 0 < δ → δ < η →
        ∃ Good : Set Λ, Dense Good ∧ IsGδ Good ∧
          (∀ ε > (0 : ℝ), ∃ k ∈ Good, ‖k‖ < ε) ∧
          ∀ k ∈ Good, ∀ {input output : HamiltonianChord (family k)
              (cobordismFixedBoundaryLower window.incomingProfile P')
              (cobordismFixedBoundaryUpper hR rest)} (u : Strip (family k) input output),
            ((input.val chordStart).1.1.im = 0 ∧
               (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
             (output.val chordStart).1.1.im = 0 ∧
               (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) →
            ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane j₀)
              (cobordismFixedBoundary_embeddingBrane j₁) δ u := by
  classical
  let _ : SecondCountableTopology Λ := secondCountableTopology_hilbertParameters
  obtain ⟨family,r,η,hr,hη,hηr,hHam,hSmooth,hOff,hTimes,hGraph,hCharts⟩ :=
    exists_mixedStage_nativeIncoming_graphClearJointAtlas D j₀ j₁ hR window ha₀ ha P' rest
      hRange₀ hRange₁ hL₀ hL₁ normalize hU hiClosed hN hdom hleft base hZero p q hx hTrans hCover
  refine ⟨family,r,η,hr,hη,hηr,hHam,hSmooth,hOff,hTimes,hGraph,?_⟩
  intro δ hδ hδη
  let L₀ := cobordismFixedBoundaryLower window.incomingProfile P'
  let L₁ := cobordismFixedBoundaryUpper hR rest
  let ht := 8 * R * horizontalTraceRotation.im
  let X (d : E₀ × E₀) := IncomingStratum D (L₀ := L₀) (L₁ := L₁)
    family (j₀ (p d.1),j₀ (p d.2)) ht
  let endpoints (d : E₀ × E₀) (out : Bool) :=
    if out then j₀ (p d.2) else j₀ (p d.1)
  let Reg (d) (z : X d) := ActualStripStateRegular
    (cobordismFixedBoundary_embeddingBrane j₀) (cobordismFixedBoundary_embeddingBrane j₁) δ z.strip
  have hZero' (k : Λ) (t : ℝ) (x : Xₘ D) : (family k).hamiltonian (t,x) = 0 := by
    rw [hHam k]
    exact hZero t x
  have hEnd (d) (z : X d) (out : Bool) :
      CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap z.strip.map) (endpoints d out) out r := by
    obtain ⟨Γ,_⟩ := hCharts z.param z.strip z.cross
    cases out
    · have he : z.strip.map (chordFinish,mid) = j₀ (p d.1) :=
        (z.strip.atInput mid).trans
          ((Native.Gluing.chord_constant_of_zeroHamiltonian (family z.param) (hZero' z.param) z.left mid).trans z.left_eq)
      change CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap z.strip.map) (j₀ (p d.1)) false r
      exact Eq.mp (congrArg (fun x : Xₘ D ↦
        CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap z.strip.map) x false r) he)
        (Γ.endReadouts true)
    · have he : z.strip.map (chordStart,mid) = j₀ (p d.2) :=
        (z.strip.atOutput mid).trans
          ((Native.Gluing.chord_constant_of_zeroHamiltonian (family z.param) (hZero' z.param) z.right mid).trans z.right_eq)
      change CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap z.strip.map) (j₀ (p d.2)) true r
      exact Eq.mp (congrArg (fun x : Xₘ D ↦
        CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap z.strip.map) x true r) he)
        (Γ.endReadouts false)
  have hLocal (d) (z : X d) :
      ∃ (r₀ ε εw : ℝ) (Bad : Set Λ), 0 < r₀ ∧ 0 < ε ∧ 0 < εw ∧
        IsClosed Bad ∧ IsNowhereDense Bad ∧ ∀ y : X d,
          ‖y.param - z.param‖ < r₀ → y.param ∉ Bad →
          let b : ℝ × ℝ → Wₘ D := fun w ↦
            (cobordismFixedBoundary_fullAmbientInclusion D) (stripMap y.strip.map w) -
              (cobordismFixedBoundary_fullAmbientInclusion D) (stripMap z.strip.map w)
          (∀ w ∈ closedStrip, ‖b w‖ ≤ ε) →
          ∀ hb : MemLp (stripJet δ b) 4 (volume.restrict openStrip),
            ‖hb.toLp (stripJet δ b)‖ < εw → Reg d y := by
    obtain ⟨Γ,hWeight⟩ := hCharts z.param z.strip z.cross
    obtain ⟨C,_,_,_,hFred,hJ⟩ := hWeight δ hδ hδη
    obtain ⟨P₀,L,_,⟨J⟩,hOnto⟩ := hJ (margin := 1) zero_lt_one
    obtain ⟨B,hB,hMat⟩ := Γ.matrixBound
    obtain ⟨ε,εw,r₀,Bad,hε,hεw,hr₀,hClosed,hThin,hApply⟩ :=
      exists_cobordismFixedBoundary_recoveredNativeRegularity_of_jointSection_labels hRange₀ hRange₁ C J
        (norm_mfderiv_cobordismFixedBoundary_fullAmbientInclusion D) hδ hFred hOnto
        (hδη.trans_le hηr) hr.le hB (hEnd d z) hMat
    exact ⟨r₀,ε,εw,Bad,hr₀,hε,hεw,hClosed,hThin,
      fun y hp hBad hVal hb hLp ↦ hApply y.strip hp hBad (hEnd d y) hVal hb hLp⟩
  obtain ⟨Good,hDense,hGδ,hReg⟩ :=
    exists_cobordismFixedBoundary_denseRegularParameters_of_orderedEndCovers
      (fun d (z : X d) ↦ z.param) (fun d (z : X d) ↦ z.strip.map) Reg
      (actualInclusion D) (actualInclusion D).contMDiff hδ.le (hδη.trans_le hηr) endpoints
      (fun d z ↦ z.strip.smooth) hEnd hLocal
  refine ⟨Good,hDense,hGδ,?_,?_⟩
  · intro ε hε
    obtain ⟨k,hkGood,hk⟩ := hDense.exists_mem_open isOpen_ball
      (show (ball (0 : Λ) ε).Nonempty from ⟨0,mem_ball_self hε⟩)
    exact ⟨k,hkGood,by simpa only [mem_ball_iff_norm,sub_zero] using hk⟩
  intro k hk input output u hCross
  obtain ⟨e,he⟩ := hCover (family k) (hZero' k) input
  obtain ⟨f,hf⟩ := hCover (family k) (hZero' k) output
  exact hReg (e,f) (⟨k,input,output,u,he.symm,hf.symm,hCross⟩ : X (e,f)) hk

end JainFirst.Pairwise
