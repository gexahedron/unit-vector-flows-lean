module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryCoefficientOverlap
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryNeckBall

/-! Read the actual selected neck ball as one bounded, smooth middle
coefficient model. It compares all displaced first jets with the literal
spatial tube at the original rate and frame, not just its residual at zero. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti TauCeti.Floer
open scoped BoundedContinuousFunction ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (Icc (-(7/4) : ℝ) (7/4)) Width
local notation "Wide" => Set.prod (Ioo (-2 : ℝ) 2) (Ioo (0 : ℝ) 1)
local notation "ds" => ((1,0) : Point)
local notation "dt" => ((0,1) : Point)

variable {X Y E H M : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {form : SmoothTwoForm I M} (A : StripData form)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
  (a : C(Square,X)) (b : C(Square,Y))
  {F₀ : X × E → E} {F₁ : Y × E → E} {U₀ : Set (X × E)} {U₁ : Set (Y × E)}
  {eL eR : E ≃L[ℝ] E} {r₀ r₁ rChart : ℝ}
  (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)

local notation "Feat" => X × Y × ℝ
local notation "TimedJet" => ℝ × (Feat × (Point →L[ℝ] Feat))
set_option quotPrecheck false in
local notation "left" => (fun z : Point ↦ a (stripParameter z.1,chordParameter z.2))
set_option quotPrecheck false in
local notation "right" => (fun z : Point ↦ b (stripParameter z.1,chordParameter z.2))
local notation "Λ" => compactChordSplice F₀ F₁ eL eR
local notation "J" => cobordismFixedBoundary_endComplex A ψ
set_option quotPrecheck false in
local notation "DarbouxTube" ℓ:max => (fun p : Point × E ↦ DirectSplice.coordinate ψ S T eL eR ℓ p.1 p.2)

omit [BoundarylessManifold I M] in
/-- The selected middle feature model exists on one open domain and says
exactly what the actual Darboux tube's two displaced coefficients are.
The original selected component readouts supply the coordinate germ.
The bound is on the physical compact-chart window; `M` remains noncompact. -/
theorem exists_retainedMiddleCoefficientData
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hF₀ : ContDiffOn ℝ ∞ F₀ U₀) (hF₁ : ContDiffOn ℝ ∞ F₁ U₁)
    (hLeft : ContDiffOn ℝ ∞ left closedStrip) (hRight : ContDiffOn ℝ ∞ right closedStrip)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hRead₀ : ∀ s x, x ∈ ball (0 : E) r₀ → F₀ (left s,x) = S.coordinateTube ψ (s,x))
    (hRead₁ : ∀ s x, x ∈ ball (0 : E) r₁ → F₁ (right s,x) = T.coordinateTube ψ (s,x))
    (hChart : ball (0 : E) rChart ⊆ ψ.target) :
    ∃ ℓ₀ : ℝ, ∀ ℓ ≥ ℓ₀, ∃ (U : Set TimedJet) (m : Point →ᵇ TimedJet),
      IsOpen U ∧ m ∈ boundedCompositionDomain U ∧
      ContDiffOn ℝ ∞ (TimedCoefficients.principal Λ J) (U ×ˢ ball 0 N.radius) ∧
      ContDiffOn ℝ ∞ (TimedCoefficients.zeroth Λ J) (U ×ˢ ball 0 N.radius) ∧
      EqOn m (GrowingJets.actualTimedJet left right ℓ) Band ∧
      (∀ z, m z = GrowingJets.actualTimedJet left right ℓ (coefficientBandClip z)) ∧
      ∀ z ∈ openStrip, z.1 ∈ Icc (-(7/4) : ℝ) (7/4) → ∀ v ∈ ball (0 : E) N.radius,
        let Φ := DarbouxTube ℓ
        let V := chartFibreFDeriv Φ z v
        let J₀ := J (z.2,Φ (z,v))
        Φ (z,v) ∈ ψ.target ∧ V.IsInvertible ∧
        TimedCoefficients.principal Λ J (m z,v) = V.inverse.comp (J₀.comp V) ∧
        TimedCoefficients.zeroth Λ J (m z,v) =
          V.inverse (spatialChartCRResidual Φ (fun _ ↦ J₀) ds dt z v) := by
  obtain ⟨trim,htrim,hFeatures⟩ := N.tail_features
  refine ⟨trim+2,fun ℓ hℓ ↦ ?_⟩
  let q := spatialSpliceMiddleFeature left right ℓ
  let U : Set TimedJet := (fun x : TimedJet ↦ x.2.1) ⁻¹' N.features
  let Φ := DarbouxTube ℓ
  have hU : IsOpen U := N.features_isOpen.preimage (continuous_fst.comp continuous_snd)
  have hqMem (z : Point) (_hz : z ∈ closedStrip) (hs : |z.1| ≤ 2) : q z ∈ N.features := by
    have hL₂ : (z+(ℓ,0)).2 = z.2 := by change z.2 + 0 = z.2; exact add_zero _
    have hR₂ : (z-(ℓ,0)).2 = z.2 := by change z.2 - 0 = z.2; exact sub_zero _
    change (a (stripParameter ((z+(ℓ,0)).1),chordParameter ((z+(ℓ,0)).2)),
      b (stripParameter ((z-(ℓ,0)).1),chordParameter ((z-(ℓ,0)).2)),pregluingCutoff z.1) ∈ N.features
    rw [hL₂,hR₂]
    exact hFeatures ℓ z.1 (chordParameter z.2) (by linarith)
  have hFbg : MapsTo (GrowingJets.actualTimedJet left right ℓ) Band U := by
    intro z hz
    exact hqMem z hz.2 ((abs_le.mpr hz.1).trans (by norm_num))
  obtain ⟨m,hm,hM,hClip⟩ := exists_actual_middle_timedCoefficientBackground left right ℓ hLeft hRight U hFbg
  have hSmooth (x : TimedJet × E) (hx : x ∈ U ×ˢ ball 0 N.radius) :
      ContDiffAt ℝ ∞ (TimedCoefficients.principal Λ J) x ∧
        ContDiffAt ℝ ∞ (TimedCoefficients.zeroth Λ J) x := by
    have hq' : x.1.2.1 ∈ N.features := hx.1
    have hV := N.displaced x.1.2.1 hq' x.2 hx.2
    exact TimedCoefficients.contDiffAt_timedCoefficients Λ J
      ((N.smooth _ ⟨hq',hx.2⟩).contDiffAt ((N.features_isOpen.prod isOpen_ball).mem_nhds ⟨hq',hx.2⟩))
      (((contDiffOn_cobordismFixedBoundary_endComplex (A := A) ψ) _
        ⟨mem_univ _,hChart hV.2.2.2.2.1⟩).contDiffAt
          ((isOpen_univ.prod ψ.open_target).mem_nhds ⟨mem_univ _,hChart hV.2.2.2.2.1⟩))
      hV.2.2.2.2.2
  refine ⟨U,m,hU,hm,fun x hx ↦ (hSmooth x hx).1.contDiffWithinAt,
    fun x hx ↦ (hSmooth x hx).2.contDiffWithinAt,hM,hClip,?_⟩
  intro z hz hzS v hv
  have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hBand : z ∈ Band := ⟨hzS,hzC⟩
  have hWide : z ∈ Wide := ⟨⟨by linarith [hzS.1],by linarith [hzS.2]⟩,hz⟩
  have hQ : q z ∈ N.features := hqMem z hzC ((abs_le.mpr hzS).trans (by norm_num))
  have hPair : (q z,v) ∈ N.features ×ˢ ball (0 : E) N.radius := ⟨hQ,hv⟩
  have hΨ := (N.smooth _ hPair).contDiffAt
    ((N.features_isOpen.prod isOpen_ball).mem_nhds hPair)
  have hLeftDiff (w : Point) (hw : w ∈ Wide) :
      DifferentiableAt ℝ F₀ (left (w+(ℓ,0)),0) := by
    have hq' := hqMem w (Ioo_subset_Icc_self hw.2)
      (abs_le.mpr ⟨hw.1.1.le,hw.1.2.le⟩)
    have hb := (N.base_domain (q w) hq').1
    exact ((hF₀ _ hb).contDiffAt (hU₀.mem_nhds hb)).differentiableAt (by simp)
  have hRightDiff (w : Point) (hw : w ∈ Wide) :
      DifferentiableAt ℝ F₁ (right (w-(ℓ,0)),0) := by
    have hq' := hqMem w (Ioo_subset_Icc_self hw.2)
      (abs_le.mpr ⟨hw.1.1.le,hw.1.2.le⟩)
    have hb := (N.base_domain (q w) hq').2.1
    exact ((hF₁ _ hb).contDiffAt (hU₁.mem_nhds hb)).differentiableAt (by simp)
  have hGerm := finiteFeature_coordinate_germ_on_buffer ψ S T eL eR ℓ N.radius
    left right F₀ F₁ hr₀ hr₁ hRead₀ hRead₁ hLeftDiff hRightDiff
    (fun w hw x hx ↦ by
      have hq' := hqMem w (Ioo_subset_Icc_self hw.2)
        (abs_le.mpr ⟨hw.1.1.le,hw.1.2.le⟩)
      have hV := N.displaced (q w) hq' x hx
      exact ⟨hV.2.2.1,hV.2.2.2.1⟩) hWide hv
  have hGeom := N.displaced (q z) hQ v hv
  have hValEq : Φ (z,v) = Λ (q z,v) := hGerm.eq_of_nhds
  have hVal : Φ (z,v) ∈ ψ.target := hValEq.symm ▸ hChart hGeom.2.2.2.2.1
  have hNeighbour : closedStrip ∈ 𝓝 z := mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz) (fun _ h ↦ Ioo_subset_Icc_self h)
  have hqd := ((contDiffOn_spatialSpliceMiddleFeature left right ℓ hLeft hRight z hzC).contDiffAt
    hNeighbour).differentiableAt (by simp)
  have hRead : m z = (z.2,q z,fderiv ℝ q z) := by
    rw [hM hBand,GrowingJets.actualTimedJet,fderivWithin_of_mem_nhds hNeighbour]
  have hV : (chartFibreFDeriv Φ z v).IsInvertible := by
    have hInsert : Continuous (fun x : E ↦ (z,x)) := continuous_const.prodMk continuous_id
    have h : (fun x : E ↦ Φ (z,x)) =ᶠ[𝓝 v] (fun x : E ↦ Λ (q z,x)) :=
      hGerm.comp_tendsto (hInsert.continuousAt (x := v))
    have he : chartFibreFDeriv Φ z v = fiberDerivative Λ (q z,v) :=
      h.fderiv_eq.trans (hasFDerivAt_fiberDerivative Λ (hΨ.differentiableAt (by simp))).fderiv
    rw [he]
    exact hGeom.2.2.2.2.2
  have hBoth := middleCoefficients_eq_darboux_of_featureGerm Λ J q Φ hqd
    (hΨ.differentiableAt (by simp)) hGerm
  rw [← hRead] at hBoth
  exact ⟨hVal,hV,hBoth⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_retainedMiddleCoefficientData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_retainedMiddleCoefficientData
