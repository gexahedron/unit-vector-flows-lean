module

public import JainFirst.Unconditional.ContinuationActualIndex.PhysicalFrozenVerticalFrameMatrix
public import JainFirst.Unconditional.ContinuationActualIndex.CompactSplice
public import JainFirst.Pairwise.MixedStageCobordismRelativeAmbientContinuity

/-! The auxiliary normalized fibre model uses this actual continuous
frame on the full physical compact strip, including both frozen cap
attachments. Its finite normalized trace returns to the original
physical branes and its exact end frame is constant in time. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4900000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
local notation "face" d => ite (d = true) chordFinish chordStart

/-- Bundle the analytic normalized frame as an actual compact native
tangent frame. The gauge and end anchoring are exactly those used by
the same-weight analytic reduction, with no new frame at the cap. -/
theorem exists_retainedMovingNormalizedCompactAmbientFrame
    {form : SmoothTwoForm I Target} {D₀ : ContinuationData form}
    {lo hi : ChordInterval → Set Target} {input output : C(ChordInterval,Target)}
    (u : ContinuationStrip D₀ lo hi input output)
    (F : CobordismFixedBoundaryAmbientFrame i (planarGaugePullbackCenter W forward u.map))
    (hEnd : ∀ d t, u.map (face d,t) = u.map (face d,chordStart)) :
    let v := planarGaugePullbackCenter W forward u.map
    let cₚ : C(Square,ℂ) := ⟨fun q ↦ (v q).1.1,v.continuous.fst.fst⟩
    let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
    let vD : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport vD),
    (∀ j, SphereStripCertifiedTails (stripSphereCoordinate vD j) (Td.coords j).matrix) →
    (∀ a, F.matrix a =
      (mixedStageCobordismRelativeProductRotationFrame D cₚ v₀ v₁ vD T₀ T₁ Td).matrix a) →
    let κ (d : Bool) := movingBoundaryClock forward (face d)
    let x (d : Bool) := u.map (face d,chordStart)
    let gain (d : Bool) := κ d * selectedPlanarProfileDerivative W (planarGaugeMotion W (-κ d) (x d)).1.1
    ∃ F' : CobordismFixedBoundaryAmbientFrame i u.map,
      Continuous (fun p : Square × Fibre ↦ (⟨u.map p.1,F'.frame p.1 p.2⟩ : TangentBundle I Target)) ∧
      (∀ z : Point, ∀ y : Fibre,
        (F'.frame (stripParameter z.1,chordParameter z.2) y : Fibre) =
          retainedMovingPhysicalVerticalFrame W forward u.map F (stripParameter z.1,chordParameter z.2)
            (continuationIndexSplicedShear (gain false) (gain true)
              (z.1,(chordParameter z.2 : ℝ)) y)) ∧
      (∀ d t y, (F'.frame (face d,t) y : Fibre) =
        retainedMovingPhysicalVerticalFrame W forward u.map F (face d,chordStart) y) ∧
      ∀ d t, F'.matrix (face d,t) = F'.matrix (face d,chordStart) := by
  dsimp only
  intro T₀ T₁ Td hCert hMat
  let v := planarGaugePullbackCenter W forward u.map
  let κ (d : Bool) := movingBoundaryClock forward (face d)
  let x (d : Bool) := u.map (face d,chordStart)
  let gain (d : Bool) := κ d * selectedPlanarProfileDerivative W (planarGaugeMotion W (-κ d) (x d)).1.1
  obtain ⟨k,hK,_hKin,hK₀,hK₁⟩ := exists_continuationIndex_compactSpliceFibre (D := D) (gain false) (gain true)
  let e (a : Square) := retainedMovingPhysicalVerticalFrame W forward u.map F a
  let f (a : Square) := (continuationIndexFibreShearEquiv (k a)).trans (e a)
  let τ := taperedGaugeClock forward
  -- This is the literal original complete target action in embedded
  -- coordinates, not another chart or a choice of tangent extension.
  let g (p : ℝ × A) : A :=
    ((cylindricalTestComplexShear W.C W.H p.1 p.2.1.1,p.2.1.2),p.2.2)
  have hg : ContDiff ℝ ∞ g :=
    (((contDiff_cylindricalTestComplexShear W.C W.H).comp
      (contDiff_fst.prodMk contDiff_snd.fst.fst)).prodMk contDiff_snd.fst.snd).prodMk contDiff_snd.snd
  let L (p : ℝ × A) : A →L[ℝ] A :=
    (fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ ℝ A)
  have hL : ContDiff ℝ ∞ L :=
    ((contDiff_infty_iff_fderiv.1 hg).2).clm_comp contDiff_const
  have hHeld (r : ℝ) (p : A) :
      fderiv ℝ (fun z : A ↦ g (r,z)) p = L (r,p) := by
    have h := (hg.differentiable (by simp) (r,p)).hasFDerivAt
    have hArg : HasFDerivAt (fun z : A ↦ (r,z)) (ContinuousLinearMap.inr ℝ ℝ A) p :=
      (hasFDerivAt_const r p).prodMk (hasFDerivAt_id p)
    exact (h.comp p hArg).fderiv
  let b (a : Square) := (τ a,i (v a))
  have hb : Continuous b := (continuous_taperedGaugeClock forward).prodMk
    ((i).contMDiff.continuous.comp v.continuous)
  let M (a : Square) := (L (b a)).comp (F.matrix a)
  let M' (a : Square) := (M a).comp (continuationIndexFibreShear (k a))
  have hMv : Continuous M := (hL.continuous.comp hb).clm_comp F.matrix.continuous
  have hM' : Continuous M' :=
    hMv.clm_comp ((contDiff_continuationIndexFibreShear (D := D)).continuous.comp k.continuous)
  have hbs : ContDiffOn ℝ ∞ (fun z : Point ↦ b (stripParameter z.1,chordParameter z.2)) closedStrip :=
    (contDiffOn_taperedGaugeClock forward).prodMk
      (((i).contMDiff.comp_contMDiffOn (planarGaugePullbackCenter_smooth W forward u.map u.smooth)).contDiffOn)
  have hMs : ContDiffOn ℝ ∞ (fun z : Point ↦ M (stripParameter z.1,chordParameter z.2)) closedStrip :=
    (hL.comp_contDiffOn hbs).clm_comp F.matrix_smooth
  have hMatPhys (a : Square) (y : Fibre) :
      M a y = mfderiv I 𝓘(ℝ,A) i (u.map a) (e a y) := by
    let gₘ : Target → Target := planarGaugeMotion (D := D) W (τ a)
    let gₐ (p : A) := g (τ a,p)
    have hm : MDifferentiableAt I I gₘ (v a) :=
      (planarGaugeDiffeomorph W (τ a)).contMDiff.mdifferentiableAt (by simp)
    have hgₐ : ContDiff ℝ ∞ gₐ := hg.comp (contDiff_const.prodMk contDiff_id)
    have hga : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,A) gₐ (i (v a)) :=
      (hgₐ.differentiable (by simp) _).mdifferentiableAt
    have hi := (i).contMDiff.mdifferentiableAt (by simp) (x := v a)
    have hi' := (i).contMDiff.mdifferentiableAt (by simp) (x := gₘ (v a))
    have hComp : gₐ ∘ (i : Target → A) = (i : Target → A) ∘ gₘ := by
      funext p
      simp only [Function.comp_apply,gₐ,g,gₘ,planarGaugeMotion,cobordismFixedBoundary_fullAmbientInclusion,
        cobordismFixedBoundary_prodAmbient_apply,SmoothEmbedding.coe_id,id_eq]
    let w : Fibre := F.frame a y
    have hLeft := mfderiv_comp_apply (v a) hga hi w
    have hRight := mfderiv_comp_apply (v a) hi' hm w
    have hLH : mfderiv 𝓘(ℝ,A) 𝓘(ℝ,A) gₐ (i (v a)) = L (b a) := by
      rw [mfderiv_eq_fderiv]
      exact hHeld (τ a) (i (v a))
    rw [hComp,hLH] at hLeft
    have h1 := hLeft.symm.trans hRight
    have hx : gₘ (v a) = u.map a := planarGaugePullbackCenter_push W forward u.map a
    have he : (e a y : Fibre) = mfderiv I I gₘ (v a) w :=
      retainedMovingPhysicalVerticalFrame_apply W forward u.map F a y
    change L (b a) (F.matrix a y) = _
    rw [F.matrix_eq]
    exact h1.trans (congrArg₂ (fun (x : Target) (y : Fibre) ↦ mfderiv I 𝓘(ℝ,A) i x y) hx he.symm)
  have hKs : ContDiffOn ℝ ∞ (fun z : Point ↦ continuationIndexFibreShear (D := D)
      (k (stripParameter z.1,chordParameter z.2))) closedStrip := by
    refine (contDiff_continuationIndexSplicedShear (D := D) (gain false) (gain true)).contDiffOn.congr ?_
    intro z hz
    have ht : (chordParameter z.2 : ℝ) = z.2 := congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
    exact (hK z.1 (chordParameter z.2)).trans (congrArg (fun t : ℝ ↦
      continuationIndexSplicedShear (gain false) (gain true) (z.1,t)) ht)
  let F' : CobordismFixedBoundaryAmbientFrame i u.map :=
    { frame := f
      matrix := ⟨M',hM'⟩
      matrix_eq := fun a y ↦ hMatPhys a (continuationIndexFibreShear (k a) y)
      matrix_smooth := hMs.clm_comp hKs }
  have hKend (d : Bool) (t : ChordInterval) : k (face d,t) = (t : ℝ)*gain d := by
    cases d
    · exact hK₀ t
    · exact hK₁ t
  have hFend (d : Bool) (t : ChordInterval) (y : Fibre) : (F'.frame (face d,t) y : Fibre) =
      retainedMovingPhysicalVerticalFrame W forward u.map F (face d,chordStart) y := by
    change (e (face d,t) (continuationIndexFibreShear (k (face d,t)) y) : Fibre) = _
    rw [hKend]
    exact retainedMovingPhysicalVerticalFrame_comp_shear_of_exactMatrix W forward d u.map F
      (x d) (hEnd d) t y T₀ T₁ Td hCert hMat
  refine ⟨F',continuous_mixedStageCobordismRelativeAmbientFrame i u.map F',?_,hFend,?_⟩
  · intro z y
    change (e _ (continuationIndexFibreShear (k (stripParameter z.1,chordParameter z.2)) y) : Fibre) = _
    rw [hK]
  · intro d t
    apply ContinuousLinearMap.ext
    intro y
    rw [F'.matrix_eq,F'.matrix_eq]
    exact congrArg₂ (fun (p : Target) (y : Fibre) ↦ mfderiv I 𝓘(ℝ,A) i p y) (hEnd d t)
      ((hFend d t y).trans (hFend d chordStart y).symm)

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedMovingNormalizedCompactAmbientFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedMovingNormalizedCompactAmbientFrame
