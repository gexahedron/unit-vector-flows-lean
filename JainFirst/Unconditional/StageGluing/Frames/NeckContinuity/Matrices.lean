module

public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Packages
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground
import all JainFirst.Floer.V4.PairExistence.StripProductTransport

/-!
# Package N4: neck continuity of the spliced matrices and alignments

`splicedMatricesContinuous : SplicedMatricesContinuous G φ` (frozen in `Packages.lean`): for a frame
family with the explicit spliced formulas (`SplicedFormula`, N2) whose literal preglue is continuous
in the neck (in `C(Square, Pt)`), the transport matrices (in `C(Square, M₃)`, compact-open topology)
and both alignments are continuous on the neck ray `[W.start, ∞)`.

The proof reads the explicit formulas (`Frames/Transport/Splice.lean`):

* `continuous_straightened_family`: straightening (the reverse chord flow `chordFlow A₀ t 0`, jointly
  smooth by `chordFlow_contMDiff`) is jointly continuous in (neck, point) along a continuous family
  of cores; hence so is the raw position `rawPt (U_R q)` of each sphere coordinate.
* The splice input `(U_R(q), Tu(lengthShift R q.1, q.2) Euᵀ f, Tv(lengthShift (-R) q.1, q.2) Evᵀ f,
  β(q.1))` is jointly continuous (`continuous_lengthShift` is joint in the shift and the point); it lies
  in `spliceOpen` at every neck of the ray (`Good`, retained in `SplicedFormula`), where `spliceFrame`
  is smooth (`contDiffOn_spliceFrame`).
* The alignment `Π_R = spherePairRotationMatrix (U_R(½,½)) c` is continuous off the antipode
  (`contDiffOn_spherePairRotationMatrix`, second clause of `Good`).
* Joint continuity on `[W.start, ∞) × Square` gives continuity into `C(Square, M₃)`
  (`ContinuousMap.continuous_of_continuous_uncurry`).
* `leftAlign R = (endLeft Tu)ᵀ Π_R` (`SplicedFormula`); `rightAlign R = Evᵀ Eu leftAlign R`
  (`PreglueFrameFamily.rightAlign_eq`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames.NeckContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames
open JainFirst.Unconditional.StageGluing.Frames.Transport
open JainFirst.Native.BlockG2 (lengthShift continuous_lengthShift)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local notation "Q" => ChordInterval × ChordInterval

/-- **Straightening is jointly continuous along a continuous family of cores**: if the core maps
`(core x).map ∈ C(Square, Pt)` depend continuously on `x`, then `(x, q) ↦ (core x).straightened a q`
is continuous (the reverse chord flow is jointly smooth in time and point). -/
theorem continuous_straightened_family {X : Type} [TopologicalSpace X] {V E : Type} [Fintype E]
    {G : Graph V E} {s : Finset E} (core : X → MixedStageCompatibleCoreMap G s)
    (a : Dart E → Vec3) (hcore : Continuous fun x ↦ (core x).map) :
    Continuous fun p : X × Q ↦ (core p.1).straightened a p.2 := by
  have hΦ := (chordFlow_contMDiff (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    (mixedStageRoundData a)
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate).continuous
  have hin : Continuous fun p : X × Q ↦
      ((((p.2.2 : ℝ), (0 : ℝ)) : ℝ × ℝ), (core p.1).map p.2) :=
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).prodMk
      continuous_const).prodMk ((hcore.comp continuous_fst).eval continuous_snd)
  refine (hΦ.comp hin).congr fun p ↦ ?_
  rw [MixedStageCompatibleCoreMap.straightened_apply]
  rfl

/-- **Package N4** (frozen `SplicedMatricesContinuous`, `Packages.lean`). -/
theorem splicedMatricesContinuous {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : SplicedMatricesContinuous G φ := by
  intro axes ε F aL P s input middle output u v a hH Tu Tv W hW hmap
  obtain ⟨hgood, hmat, hleft⟩ := hW
  -- the straightened literal preglue, jointly in (neck, point)
  have hU : Continuous fun p : Ici W.start × Q ↦
      (FullPhysicalPreglue.core G ((W.construction p.1.val p.1.property).physical G φ P)).straightened
        a p.2 :=
    continuous_straightened_family
      (fun R : Ici W.start ↦ FullPhysicalPreglue.core G ((W.construction R.val R.property).physical G φ P))
      a hmap
  -- the raw position of each sphere coordinate
  have hraw : ∀ d : Dart E, Continuous fun p : Ici W.start × Q ↦
      rawPt ((spliceDataAt G a ((W.construction p.1.val p.1.property).physical G φ P) d).U p.2) := by
    intro d
    exact (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
      (continuous_subtype_val.comp ((continuous_apply d).comp hU))
  -- the alignment `Π_R`
  have halign : ∀ d : Dart E, Continuous fun R : Ici W.start ↦
      (spliceDataAt G a ((W.construction R.val R.property).physical G φ P) d).align
        (middle.val chordStart d) := by
    intro d
    have hx : Continuous fun R : Ici W.start ↦
        (rawPt ((spliceDataAt G a ((W.construction R.val R.property).physical G φ P) d).U
          (stripTransportMidpoint, stripTransportMidpoint)), rawPt (middle.val chordStart d)) :=
      ((hraw d).comp (continuous_id.prodMk continuous_const)).prodMk continuous_const
    exact (contDiffOn_spherePairRotationMatrix (n := 0)).continuousOn.comp_continuous hx
      fun R ↦ (hgood R.val R.property d).2
  -- the transport matrices
  have hmatC : ∀ d : Dart E, Continuous fun R : Ici W.start ↦
      ((W.transport R.val R.property).coords d).matrix := by
    intro d
    have hR : Continuous fun p : Ici W.start × Q ↦ (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hs₁ : Continuous fun p : Ici W.start × Q ↦ ((lengthShift (p.1 : ℝ) p.2.1, p.2.2) : Q) :=
      (continuous_lengthShift.comp (hR.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)
    have hs₂ : Continuous fun p : Ici W.start × Q ↦
        ((lengthShift (-(p.1 : ℝ)) p.2.1, p.2.2) : Q) :=
      (continuous_lengthShift.comp (hR.neg.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)
    have hin : Continuous fun p : Ici W.start × Q ↦
        (spliceDataAt G a ((W.construction p.1.val p.1.property).physical G φ P) d).input
          (Tu.coords d) (Tv.coords d) (orthoVec (middle.val chordStart d)) p.2 :=
      (hraw d).prodMk ((((Tu.coords d).matrix.continuous.comp hs₁).matrix_mulVec
        continuous_const).prodMk ((((Tv.coords d).matrix.continuous.comp hs₂).matrix_mulVec
          continuous_const).prodMk (continuous_spliceCutoff.comp (continuous_fst.comp continuous_snd))))
    have hframe : Continuous fun p : Ici W.start × Q ↦
        spliceFrame (rawPt (middle.val chordStart d)) (orthoVec (middle.val chordStart d))
          ((spliceDataAt G a ((W.construction p.1.val p.1.property).physical G φ P) d).input
            (Tu.coords d) (Tv.coords d) (orthoVec (middle.val chordStart d)) p.2) :=
      (contDiffOn_spliceFrame _ _).continuousOn.comp_continuous hin
        fun p ↦ SpliceData.input_mem_spliceOpen (hgood p.1.val p.1.property d) p.2
    have hM := hframe.mul ((halign d).comp continuous_fst)
    refine ContinuousMap.continuous_of_continuous_uncurry _ (hM.congr fun p ↦ ?_)
    obtain ⟨R, q⟩ := p
    change _ = ((W.transport R.val R.property).coords d).matrix q
    rw [hmat R.val R.property d]
    rfl
  -- the left alignment
  have hleftC : ∀ d : Dart E, Continuous fun R : Ici W.start ↦ W.leftAlign R.val d := by
    intro d
    have h := (continuous_const : Continuous fun _ : Ici W.start ↦
      Matrix.transpose (endLeft (Tu.coords d))).mul (halign d)
    refine h.congr fun R ↦ ?_
    rw [hleft R.val R.property d]
    rfl
  -- the right alignment
  have hrightC : ∀ d : Dart E, Continuous fun R : Ici W.start ↦ W.rightAlign R.val d := by
    intro d
    have h := (continuous_const : Continuous fun _ : Ici W.start ↦
      Matrix.transpose ((Tv.coords d).matrix (chordStart, stripTransportMidpoint)) *
        (Tu.coords d).matrix (chordFinish, stripTransportMidpoint)).mul (hleftC d)
    refine h.congr fun R ↦ ?_
    rw [W.rightAlign_eq R.val d R.property]
    rfl
  exact ⟨hmatC, hleftC, hrightC⟩

end JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
