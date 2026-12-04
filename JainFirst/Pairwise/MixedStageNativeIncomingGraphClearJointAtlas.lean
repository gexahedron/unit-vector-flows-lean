module

public import JainFirst.Pairwise.MixedStageCobordismRelativeFamilyUniformSections
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeIncomingGraphClearJoint

/-! The proper-phase incoming window and physical Fredholm atlas use
one selected compatible family and one positive weight interval. -/

public noncomputable section

open Bundle CategoryTheory Function Manifold MeasureTheory Set TauCeti Topology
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

local instance nativeIncomingWeightedJointAtlasExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

/-- The selected graph-clear family has an original physically framed
weighted Fredholm chart and onto joint derivative at every actual
cross-incoming strip, throughout one uniform positive weight interval.
This is before the fixed-parameter regularity and quotient steps. -/
theorem exists_mixedStage_nativeIncoming_graphClearJointAtlas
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
      ∀ k {input output : HamiltonianChord (family k)
          (cobordismFixedBoundaryLower window.incomingProfile P')
          (cobordismFixedBoundaryUpper hR rest)} (u : Strip (family k) input output),
        ((input.val chordStart).1.1.im = 0 ∧
           (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
         (output.val chordStart).1.1.im = 0 ∧
           (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) →
        let h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀ := fun s ↦ hRange₀.symm ▸ u.atLower s
        let h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁ := fun s ↦ hRange₁.symm ▸ u.atUpper s
        ∃ Γ : MixedStageCobordismFamilyPhysicalSections D j₀ j₁ u h₀ h₁ r η,
          ∀ δ : ℝ, 0 < δ → δ < η →
          ∃ C : CobordismFixedBoundarySpatialSectionData (family k) Γ.tube δ
              planes[j₀,j₁,u.map,Γ.frame.frame,h₀,h₁],
            C.S.map 0 = u.map ∧ C.sectionMap 0 = 0 ∧ HasFDerivAt C.sectionMap C.linearization 0 ∧
              C.linearization.IsFredholm ∧
            ∀ {margin : ℝ}, 0 < margin →
            ∃ (P₀ : Λ → StripLp (E := Rₘ D) 4) (L : Λ →L[ℝ] StripLp (E := Rₘ D) 4),
              P₀ k = C.sectionMap 0 ∧
              Nonempty (CobordismFixedBoundaryNormedJointSection u C family k P₀ L (closure O) margin) ∧
              Surjective (C.linearization.coprod L) := by
  let O := cobordismFixedBoundary_upperGraphClearWindow (D → UnitSphere) window.C window.B window.H a
  let hω := SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic (sphereProductForm_isSymplectic D)
  obtain ⟨family,hHam,hSmooth,hOff,hTime,hGraph,_,hJoint⟩ :=
    exists_cobordismFixedBoundary_nativeIncoming_graphClearJointFamily
      hR window ha₀ ha P' rest (nativeForm D) hω.isNondegenerate
      (actualInclusion D) normalize j₀ j₁ hU hiClosed hN hdom hleft base hZero
  have hZero' (k : Λ) (t : ℝ) (x : Xₘ D) : (family k).hamiltonian (t,x) = 0 := by
    rw [hHam k]
    exact hZero t x
  have hEnd (e : E₀) (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : (t,j₀ (p e)) ∉ closure O := by
    apply hGraph (t,j₀ (p e))
    have hz : j₀ (p e) ∈ cobordismFixedBoundaryLower window.incomingProfile P' :=
      hRange₀ ▸ mem_range_self (p e)
    obtain ⟨x,hx⟩ := hz.1
    change cobordismFixedPlanarParam window.incomingProfile x = (j₀ (p e)).1.1 at hx
    rw [← hx, cobordismFixedPlanarParam_re, cobordismFixedPlanarParam_im]
  have hCov (k : Λ) (g : HamiltonianChord (family k)
      (cobordismFixedBoundaryLower window.incomingProfile P')
      (cobordismFixedBoundaryUpper hR rest)) : ∃ e : E₀, j₀ (p e) = g.val chordStart :=
    hCover (family k) (hZero' k) g
  obtain ⟨r,hr,η,hη,hηr,hCharts⟩ :=
    exists_mixedStageCobordismRelativeFamilyUniformLabelSections D j₀ j₁ hRange₀ hRange₁
      hL₀ hL₁ family hZero' p q hx hTrans hCov isClosed_closure hEnd
      (fun k z hz ↦ hOff k z (Or.inr (fun hh ↦ hz (subset_closure hh))))
  refine ⟨family,r,η,hr,hη,hηr,hHam,hSmooth,hOff,hTime,hGraph,?_⟩
  intro k input output u hEnds h₀ h₁
  obtain ⟨Γ⟩ := hCharts k u
  refine ⟨Γ,?_⟩
  intro δ hδ hsmall
  obtain ⟨C,hmap,hzero,hder,hFred⟩ := Γ.weighted δ hδ.le hsmall
  refine ⟨C,hmap,hzero,hder,hFred,?_⟩
  intro margin hm
  exact hJoint k u hEnds C hFred hm

end JainFirst.Pairwise
