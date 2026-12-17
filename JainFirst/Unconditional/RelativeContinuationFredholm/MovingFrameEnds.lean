module

public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingFrame
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmProjectedSphereJet
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFullChordLinear
import all JainFirst.Pairwise.NativeSelectedContinuationSectionGauge

/-! The retained raw frame in the exact moving continuation has both
sphere factors and the remaining product's full limiting jet at the
original end rate. Its raw planar block is exactly constant. The forward
physical readout still acts with its true nonconstant width taper. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

open JainFirst.Pairwise.NativeRelativeContinuationMoving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8900000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "S" => Floer.closedStrip
local notation "side" out => ite (out = true) chordStart chordFinish
local notation "tail" out => ite (out = true) (atBot : Filter ℝ) atTop

private theorem relative_contDiffOn_operatorProdMap
    {V₀ V₁ W₀ W₁ : Type}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    {f : Point → V₀ →L[ℝ] W₀} {g : Point → V₁ →L[ℝ] W₁}
    (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S) :
    ContDiffOn ℝ ∞ (fun z ↦ (f z).prodMap (g z)) S :=
  (ContinuousLinearMap.prodMapL ℝ V₀ W₀ V₁ W₁).contDiff.comp_contDiffOn (hf.prodMk hg)

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

theorem relativeReference_frame_fullChordJet
    {form : SmoothTwoForm I Target} {D₀ : ContinuationData form}
    {lower upper : ChordInterval → Set Target}
    {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip D₀ lower upper input output) (Tref : ℝ)
    (out : Bool) (g : C(ChordInterval, Target)) {r : ℝ}
    (hEnd : ContinuationEndJetsAt u out g r)
    (hg : ContMDiffOn 𝓘(ℝ, Point) I ∞ (fun z : Point ↦ g (chordParameter z.2)) S)
    (hFace : ∀ τ : ChordInterval, u.map (side out,τ) = g τ)
    (F : CobordismFixedBoundaryAmbientFrame i (sectionGaugePhysicalMap W forward Tref 0 u.map))
    (hData : MovingFrameRotationData (sectionGaugePhysicalMap W forward Tref 0 u.map) F) :
    let a (z : Point) := F.matrix (side out,chordParameter z.2)
    ContDiffOn ℝ ∞ a S ∧
      FullChordJet (stripMap F.matrix) a (tail out) (fun s ↦ Real.exp (-r * |s|)) := by
  let v := sectionGaugePhysicalMap W forward Tref 0 u.map
  let v₀ : C(Square, UnitSphere) := ⟨fun q ↦ (v q).1.2.1, v.continuous.fst.snd.fst⟩
  let v₁ : C(Square, UnitSphere) := ⟨fun q ↦ (v q).1.2.2, v.continuous.fst.snd.snd⟩
  let d : C(Square, D → UnitSphere) := ⟨fun q ↦ (v q).2, v.continuous.snd⟩
  let π₀ (x : Target) := x.1.2.1
  let π₁ (x : Target) := x.1.2.2
  let πk (k : D) (x : Target) := x.2 k
  have hπ₀ : ContMDiff I (𝓡 2) ∞ π₀ := contMDiff_fst.comp (contMDiff_snd.comp contMDiff_fst)
  have hπ₁ : ContMDiff I (𝓡 2) ∞ π₁ := contMDiff_snd.comp (contMDiff_snd.comp contMDiff_fst)
  have hπk (k : D) : ContMDiff I (𝓡 2) ∞ (πk k) := by
    have hk : ContMDiff (sphereProductModel D) (𝓡 2) ∞ (fun x : D → UnitSphere ↦ x k) := contMDiff_apply
    exact hk.comp contMDiff_snd
  obtain ⟨T₀,T₁,Td,hC₀,hC₁,hCd,hF⟩ := hData
  obtain ⟨ha₀,hJ₀⟩ := projectedSphere_frame_fullChordJet u out g hEnd hg hFace
    π₀ hπ₀ v₀ (fun _ ↦ rfl) T₀ hC₀
  obtain ⟨ha₁,hJ₁⟩ := projectedSphere_frame_fullChordJet u out g hEnd hg hFace
    π₁ hπ₁ v₁ (fun _ ↦ rfl) T₁ hC₁
  obtain ⟨had,hJd⟩ := projectedSphere_productFrame_fullChordJet u out g hEnd hg hFace
    πk hπk d (fun _ _ ↦ rfl) Td hCd
  let F₀ := continuationRetainedCertFrameSphere v₀ T₀
  let F₁ := continuationRetainedCertFrameSphere v₁ T₁
  let Fd := continuationRetainedCertFrameSphereProduct d Td
  let C := (ContinuousLinearMap.id ℝ ℂ)
  let μ (s : ℝ) := Real.exp (-r * |s|)
  have hμ (s : ℝ) : 0 ≤ μ s := Real.exp_nonneg _
  have hF₀ := F₀.matrix_smooth
  have hF₁ := F₁.matrix_smooth
  have hFd := Fd.matrix_smooth
  have hI : ContDiffOn ℝ ∞ (fun _ : Point ↦ C) S := contDiffOn_const
  have hIJ := FullChordJet.refl (fun _ : Point ↦ C) (tail out) μ hμ
  have hf₂ := relative_contDiffOn_operatorProdMap hF₀ hF₁
  have ha₂ := relative_contDiffOn_operatorProdMap ha₀ ha₁
  have hj₂ := hJ₀.operatorProdMap hJ₁ (hF₀.differentiableOn (by simp))
    (ha₀.differentiableOn (by simp)) (hF₁.differentiableOn (by simp)) (ha₁.differentiableOn (by simp)) hμ
  have hf₃ := relative_contDiffOn_operatorProdMap hI hf₂
  have ha₃ := relative_contDiffOn_operatorProdMap hI ha₂
  have hj₃ := hIJ.operatorProdMap hj₂ (hI.differentiableOn (by simp)) (hI.differentiableOn (by simp))
    (hf₂.differentiableOn (by simp)) (ha₂.differentiableOn (by simp)) hμ
  have ha₄ := relative_contDiffOn_operatorProdMap ha₃ had
  have hj₄ := hj₃.operatorProdMap hJd (hf₃.differentiableOn (by simp)) (ha₃.differentiableOn (by simp))
    (hFd.differentiableOn (by simp)) (had.differentiableOn (by simp)) hμ
  have hOne : (fun z : Point ↦ stripMap F.matrix z) =
      fun z ↦ (C.prodMap ((stripMap F₀.matrix z).prodMap (stripMap F₁.matrix z))).prodMap
        (stripMap Fd.matrix z) := funext fun _ ↦ hF _
  have hTwo : (fun z : Point ↦ F.matrix (side out,chordParameter z.2)) =
      fun z ↦ (C.prodMap ((F₀.matrix (side out,chordParameter z.2)).prodMap
        (F₁.matrix (side out,chordParameter z.2)))).prodMap (Fd.matrix (side out,chordParameter z.2)) :=
    funext fun _ ↦ hF _
  change ContDiffOn ℝ ∞ _ S ∧ FullChordJet (fun z : Point ↦ stripMap F.matrix z) _ _ _
  rw [hOne,hTwo]
  exact ⟨ha₄,hj₄⟩

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
