module

public import JainFirst.Floer.ProjectiveBlockStructures
import all JainFirst.Floer.ProjectiveBlockStructures
import all JainFirst.Floer.CalibratedBlockHamiltonians
import all JainFirst.Floer.AffineMovingPreparedStructures
import all JainFirst.Floer.UnaryStripPerturbations

/-! Joint smoothness of the signed compatible structure when the body domain also varies. -/

open Bundle Complex Function Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip Floer.CayleyEnds MarkedAffineSplice ProjectiveBlock

set_option backward.isDefEq.respectTransparency false

variable {A E H M O : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {n m : ℕ}

/-- The actual signed mask structure depends smoothly on the moving component angles, measured
projective marks, calibrated finite centers, and the original source point. -/
theorem projectiveBlockStructure_family_contMDiffAt
    (P : O → O → StripData form) (Y : Fin (m + 1) → O) (h₀ : form.Compatible J₀)
    (expand : ConsecutiveMarkBlock m → ConsecutiveMarkBlock n) (d : A → PolygonDomain m)
    (q : A → ProjectiveBlockStructureSource n m) {p : A × M}
    (hd : ContDiffAt ℝ ∞ (fun a ↦ (d a).angle) p.1) (hq : ContDiffAt ℝ ∞ q p.1)
    (hz : (q p.1).2 ∈ (d p.1).surface) (hGuards : ∀ B,
      radialDiff (outputHalfPlaneCoordinate (d p.1) (q p.1).2) ((q p.1).1.1 (expand B).first) ≠ 0 ∧
        (q p.1).1.1 (expand B).last ≠ 1 ∧
        ∀ j, (expand B).IsNeighbor j → (q p.1).1.1 (expand B).first ≠ (q p.1).1.1 j)
    (hCenter : ∀ B, outputHalfPlaneCoordinate (d p.1) (q p.1).2 ≠ ((q p.1).1.2 B : ℂ)) :
    ContMDiffAt (𝓘(ℝ,A).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun x : A × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x.2
        ((projectiveBlockStructure P Y h₀ (d x.1) expand (q x.1)).toEndomorphism x.2)) p := by
  unfold projectiveBlockStructure
  refine simplexMaskStructure_family_contMDiffAt h₀
    (fun B a ↦ projectiveBlockStructureCandidate P Y (d a) (q a) B)
    (fun _ _ ↦ MarkedAffineSplice.AffineEndRadii.freeze_compatible _ _)
    (fun a ↦ projectiveBlockStructureMask (d a) expand (q a))
    (fun _ _ ↦ projectiveBlockMask_mem_Icc _ _ _) (fun B ↦ ?_) (fun B ↦ ?_)
  · let F (a : A) := ((q a).1.1,outputHalfPlaneCoordinate (d a) (q a).2)
    have hF : ContDiffAt ℝ ∞ F p.1 := hq.fst.fst.prodMk (contDiffAt_outputHalfPlaneCoordinate hd hq.snd hz)
    obtain ⟨hr,hl,hn⟩ := hGuards B
    exact (projectiveBlockMask_contDiffAt (expand B) (p := F p.1) hr hl hn).comp p.1 hF
  · let F (a : A) := ((q a).1.2 B,(outputFrame (d a)).toFun (q a).2)
    have hc : ContDiffAt ℝ ∞ (fun a ↦ (q a).1.2 B) p.1 :=
      (contDiff_apply ℝ (fun _ : ConsecutiveMarkBlock m ↦ ℝ) B).contDiffAt.comp p.1 hq.fst.snd
    have hF : ContDiffAt ℝ ∞ F p.1 := hc.prodMk (contDiffAt_outputFrame_map hd hq.snd)
    obtain ⟨hD,hOne⟩ := DomainTree.outputFrame_on_surface hz
    have h0 : halfPlaneCoordinate ((outputFrame (d p.1)).toFun (q p.1).2) - ((q p.1).1.2 B : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (hCenter B)
    have ht := ((centeredTime_joint_contDiffAt ((q p.1).1.2 B) hD hOne h0).comp p.1 hF).contMDiffAt
    simpa only [projectiveBlockStructureCandidate, centeredReferenceTime, freezeSmooth_endomorphism, Function.comp_def, F]
      using ((blockPairData P Y B).complexStructure.contMDiff_tangentEndomorphism.contMDiffAt.comp p
        ((ht.comp p contMDiffAt_fst).prodMk contMDiffAt_snd))

end JainFirst.NativeInterface.V2

