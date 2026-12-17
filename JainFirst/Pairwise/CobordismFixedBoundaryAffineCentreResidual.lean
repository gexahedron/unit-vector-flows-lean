module

public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalCentreComparison

/-! The affine ambient model gives a direct formula for the first-order
residual, using only physical centre and frame derivatives. -/

@[expose] public noncomputable section

open Filter Manifold Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold
open JainFirst.Floer JainFirst.Floer.V4

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {B E W : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- An ambient calculation device; it need not parametrize the manifold
off the centre. -/
def affineCentreFrameTube (f : B → W) (A : B → E →L[ℝ] W)
    (p : B × E) : W := f p.1 + A p.1 p.2

theorem affineCentreFrameTube_contDiffAt
    {f : B → W} {A : B → E →L[ℝ] W} {z : B}
    (hf : ContDiffAt ℝ ∞ f z) (hA : ContDiffAt ℝ ∞ A z) :
    ContDiffAt ℝ ∞ (affineCentreFrameTube f A) (z,0) :=
  (hf.comp (z,(0 : E)) contDiff_fst.contDiffAt).add
    ((hA.comp (z,(0 : E)) contDiff_fst.contDiffAt).clm_apply contDiff_snd.contDiffAt)

theorem affineCentreFrameTube_fderiv_apply
    {f : B → W} {A : B → E →L[ℝ] W} {z : B} (x : E)
    (hf : DifferentiableAt ℝ f z) (hA : DifferentiableAt ℝ A z)
    (q : B × E) :
    fderiv ℝ (affineCentreFrameTube f A) (z,x) q =
      fderiv ℝ f z q.1 + (A z q.2 + fderiv ℝ A z q.1 x) := by
  have hp := hasFDerivAt_fst (𝕜 := ℝ) (p := (z,x))
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := (z,x))
  have hd := (hf.hasFDerivAt.comp (z,x) hp).add
    ((hA.hasFDerivAt.comp (z,x) hp).clm_apply hs)
  change HasFDerivAt (affineCentreFrameTube f A) _ (z,x) at hd
  rw [hd.fderiv]
  rfl

/-- The state derivative in an affine tube consists of the two frame
derivatives and the derivative of the compatible structure applied
to the actual centre's time derivative. -/
theorem affineCentreFrameTube_residual_hasFDerivAt
    {f : B → W} {A : B → E →L[ℝ] W} {J : W → W →L[ℝ] W}
    (z s t : B) (hf : DifferentiableAt ℝ f z) (hA : DifferentiableAt ℝ A z)
    (hJ : DifferentiableAt ℝ J (f z)) :
    HasFDerivAt (tubeAmbientResidual (affineCentreFrameTube f A) J z s t)
      (fderiv ℝ A z s + ((J (f z)).comp (fderiv ℝ A z t) +
        ((fderiv ℝ J (f z)).comp (A z)).flip (fderiv ℝ f z t))) 0 := by
  let val (x : E) := f z + A z x
  let jet (w : B) (x : E) := fderiv ℝ f z w + fderiv ℝ A z w x
  have hv : HasFDerivAt val (A z) 0 :=
    (A z).hasFDerivAt.const_add (f z)
  have hc : val 0 = f z := by simp [val]
  have hJet (w : B) : HasFDerivAt (jet w) (fderiv ℝ A z w) 0 :=
    (fderiv ℝ A z w).hasFDerivAt.const_add (fderiv ℝ f z w)
  have hJet0 (w : B) : jet w 0 = fderiv ℝ f z w := by simp [jet]
  have hj : HasFDerivAt (J ∘ val) ((fderiv ℝ J (f z)).comp (A z)) 0 :=
    (show HasFDerivAt J (fderiv ℝ J (f z)) (val 0) by rw [hc]; exact hJ.hasFDerivAt).comp 0 hv
  have he : tubeAmbientResidual (affineCentreFrameTube f A) J z s t =
      (fun x ↦ jet s x + J (val x) (jet t x)) := by
    funext x
    unfold tubeAmbientResidual
    rw [affineCentreFrameTube_fderiv_apply x hf hA, affineCentreFrameTube_fderiv_apply x hf hA]
    simp [jet, val, affineCentreFrameTube]
  rw [he]
  have H := (hJet s).add (hj.clm_apply (hJet t))
  rw [Function.comp_apply, hc, hJet0] at H
  exact H

section OriginalSection

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix} {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace CobordismFixedBoundarySpatialSectionData

variable (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
include C

local notation "Λ" => T.smoothReadout
local notation "J" => spatialAmbientStructure i C.normalize A.complexStructure
local notation "ds" => ((1,0) : Point)
local notation "dt" => ((0,1) : Point)

/-- The genuine unprojected zeroth-order coefficient has an intrinsic
formula using just the actual embedded centre and the actual frame on
that centre, even for an original tube that is not a product. -/
theorem ambientZerothResidual_hasFDerivAt_affine_frame
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u₀) closedStrip)
    (z : Point) (hz : z ∈ openStrip) :
    let f : Point → W := i ∘ stripMap u₀
    let B : Point → E →L[ℝ] W :=
      fun w ↦ F.matrix (stripParameter w.1, chordParameter w.2)
    let Jz : W → W →L[ℝ] W := fun x ↦ J (z.2,x)
    HasFDerivAt (cobordismFixedBoundary_ambientZerothResidual Λ J (C.background z))
      (fderiv ℝ B z ds + ((Jz (f z)).comp (fderiv ℝ B z dt) +
        ((fderiv ℝ Jz (f z)).comp (B z)).flip (fderiv ℝ f z dt))) 0 := by
  intro f B Jz
  have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hn : closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hf : ContDiffAt ℝ ∞ f z :=
    ((i.contMDiff.comp_contMDiffOn hu).contDiffOn z hc).contDiffAt hn
  have hB : ContDiffAt ℝ ∞ B z := (F.matrix_smooth z hc).contDiffAt hn
  have hmem : (z.2,f z) ∈ (univ : Set ℝ) ×ˢ C.O :=
    ⟨mem_univ _, C.ambientInclusion (mem_range_self (stripMap u₀ z))⟩
  have hJ : ContDiffAt ℝ ∞ Jz (f z) :=
    ((contDiffOn_spatialAmbientStructure i C.normalize A.complexStructure C.O_open
      i.contMDiff C.normalize_smooth _ hmem).contDiffAt
        ((isOpen_univ.prod C.O_open).mem_nhds hmem)).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  let Ψ := affineCentreFrameTube f B
  have hΨ : ContDiffAt ℝ ∞ Ψ (z,0) := affineCentreFrameTube_contDiffAt hf hB
  have hCentre : f =ᶠ[nhds z] (fun y ↦ Ψ (y,0)) := by
    exact Filter.Eventually.of_forall (fun y ↦ by simp [Ψ, affineCentreFrameTube])
  have hd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ B y :=
    (((hf.of_le (m := 1) (by simp)).eventually (by simp)).and
      ((hB.of_le (m := 1) (by simp)).eventually (by simp))).mono
        (fun _ ⟨h₁,h₂⟩ ↦ ⟨h₁.differentiableAt (by simp), h₂.differentiableAt (by simp)⟩)
  have hFrame (v : E) : (fun y : Point ↦ B y v) =ᶠ[nhds z]
      (fun y ↦ fderiv ℝ Ψ (y,0) (0,v)) := by
    filter_upwards [hd] with y hy
    change B y v = fderiv ℝ (affineCentreFrameTube f B) (y,0) (0,v)
    rw [affineCentreFrameTube_fderiv_apply 0 hy.1 hy.2]
    simp
  have hD := C.ambientZerothResidual_hasFDerivAt_of_matching_physical_tube
    hu z hz hΨ hCentre hFrame
  have H := affineCentreFrameTube_residual_hasFDerivAt z ds dt
    (hf.differentiableAt (by simp)) (hB.differentiableAt (by simp)) (hJ.differentiableAt (by simp))
  change HasFDerivAt (cobordismFixedBoundary_ambientZerothResidual Λ J (C.background z))
    (fderiv ℝ (tubeAmbientResidual (affineCentreFrameTube f B) Jz z ds dt) 0) 0 at hD
  rw [H.fderiv] at hD
  exact hD

end CobordismFixedBoundarySpatialSectionData

end OriginalSection

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.affineCentreFrameTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.affineCentreFrameTube

/-- info: 'JainFirst.Pairwise.affineCentreFrameTube_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.affineCentreFrameTube_contDiffAt

/-- info: 'JainFirst.Pairwise.affineCentreFrameTube_fderiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.affineCentreFrameTube_fderiv_apply

/-- info: 'JainFirst.Pairwise.affineCentreFrameTube_residual_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.affineCentreFrameTube_residual_hasFDerivAt

/-- info: 'JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.ambientZerothResidual_hasFDerivAt_affine_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.ambientZerothResidual_hasFDerivAt_affine_frame
