module

public import JainFirst.Pairwise.TrineHeightCoherentIndexPhase
public import JainFirst.Native.StripAnalysis.StripUnfrozenBoundaryFrames
public import JainFirst.Native.StripAnalysis.StripEuclideanUniformGaugeFrameIndex
import all JainFirst.Floer.Strip
import all JainFirst.Pairwise.TrineHeightCoherentIndexPhase
import all JainFirst.Pairwise.TrineSpatialCoherentCappedPhase
import all JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex
import all JainFirst.Pairwise.TrineSpatialMaslovPlaneReadout
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
import all JainFirst.Native.StripAnalysis.StripUnfrozenBoundaryFrames
import all JainFirst.Native.StripAnalysis.StripPlateauCompactification
import all JainFirst.Native.StripAnalysis.StripRelativeFrameMaslov

/-!
# The coherent index and the original compactified boundary angle

The squared determinant of an actual complex boundary frame defines a
circle path. Its lower-minus-upper angle change is unchanged when a
complex gauge extending over the compactified square is the identity on
both complete end faces. The prescribed endpoint normalization therefore
computes the actual full index from the unfrozen boundary angle.
-/

public noncomputable section

open Complex Filter Function Manifold Matrix Matrix.UnitaryGroup Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Elementwise Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface Native.Slice.Block Native.StripAnalysis TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "J₀" => triangleProductStructure
local notation "U₃" => Matrix.unitaryGroup (Fin 3) ℂ
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "edge" b:max => (if b then (1 : I) else 0)
local instance trineCoherentPhaseAngleFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- The literal squared-determinant path of one actual compactified
complex boundary frame. -/
@[expose]
def trineComplexBoundaryPhasePath (F : I → H ≃L[ℂ] H)
    (hF : Continuous fun t ↦ (F t : H →L[ℂ] H)) :
    Path (complexFrameSquaredPhase (F 0)) (complexFrameSquaredPhase (F 1)) :=
  ⟨⟨fun t ↦ complexFrameSquaredPhase (F t), hF.normalizedDet.pow 2⟩, rfl, rfl⟩

/-- The lower-minus-upper angle change of the original complex frames.
Both paths have the increasing native compactified longitudinal parameter. -/
@[expose]
def trineComplexBoundaryAngle (F : Bool → I → H ≃L[ℂ] H)
    (hF : ∀ b, Continuous fun t ↦ (F b t : H →L[ℂ] H)) : ℝ :=
  Circle.angleChange (trineComplexBoundaryPhasePath (F false) (hF false)) -
    Circle.angleChange (trineComplexBoundaryPhasePath (F true) (hF true))

/-- A change of actual complex frame extending over the whole square and
equal to the identity on both complete chord faces contributes zero net
boundary angle. -/
theorem trineComplexBoundaryAngle_eq_of_square
    (E F : Bool → I → H ≃L[ℂ] H) (G : I × I → H ≃L[ℂ] H)
    (hE : ∀ b, Continuous fun t ↦ (E b t : H →L[ℂ] H))
    (hF : ∀ b, Continuous fun t ↦ (F b t : H →L[ℂ] H))
    (hG : Continuous fun q ↦ (G q : H →L[ℂ] H))
    (hGL : ∀ t, G (0, t) = ContinuousLinearEquiv.refl ℂ H)
    (hGR : ∀ t, G (1, t) = ContinuousLinearEquiv.refl ℂ H)
    (hComp : ∀ b t, F b t = (E b t).trans (G (t, edge b))) :
    trineComplexBoundaryAngle F hF = trineComplexBoundaryAngle E hE := by
  let g (b : Bool) (t : I) := G (t, edge b)
  have hg (b : Bool) : Continuous fun t ↦ (g b t : H →L[ℂ] H) :=
    hG.comp (continuous_id.prodMk continuous_const)
  have hGauge :
      Circle.angleChange (trineComplexBoundaryPhasePath (g false) (hg false)) =
        Circle.angleChange (trineComplexBoundaryPhasePath (g true) (hg true)) := by
    apply Circle.angleChange_eq_of_homotopy
      (trineComplexBoundaryPhasePath (g false) (hg false))
      (trineComplexBoundaryPhasePath (g true) (hg true))
      ⟨fun z ↦ complexFrameSquaredPhase (G (z.2, z.1)),
        (hG.comp continuous_swap).normalizedDet.pow 2⟩
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    intro τ
    change complexFrameSquaredPhase (G (1, τ)) / complexFrameSquaredPhase (G (0, τ)) =
      complexFrameSquaredPhase (G (1, 0)) / complexFrameSquaredPhase (G (0, 0))
    rw [hGR, hGL, hGR, hGL]
  have hChange (b : Bool) :
      Circle.angleChange (trineComplexBoundaryPhasePath (F b) (hF b)) =
        Circle.angleChange (trineComplexBoundaryPhasePath (E b) (hE b)) +
          Circle.angleChange (trineComplexBoundaryPhasePath (g b) (hg b)) := by
    rw [← Circle.angleChange_mul]
    apply Circle.angleChange_congr
    intro t
    change complexFrameSquaredPhase (F b t) =
      complexFrameSquaredPhase (E b t) * complexFrameSquaredPhase (G (t, edge b))
    rw [hComp, complexFrameSquaredPhase_trans]
  simp only [trineComplexBoundaryAngle, hChange, hGauge]
  ring

/-- Compactifying the actual plateau frames turns the coherent capped
integer into the exact boundary-angle formula. -/
theorem TrineCoherentBoundaryPhaseIndexRealization.compact_boundaryAngle
    {U : Bool → ℝ → U₃} {W : Bool → Bool → U₃}
    {q : Bool → Fin 3 → ℝ} {r : ℝ} {index : ℤ}
    (h : TrineCoherentBoundaryPhaseIndexRealization U W q r index)
    (B : Bool → C(I, U₃))
    (hBs : ∀ b s, B b (stripParameter s) = U b s)
    (hBL : ∀ b, B b 0 = W b false) (hBR : ∀ b, B b 1 = W b true)
    (hTail : ∀ b (d : Bool) s, (if d then r ≤ s else s ≤ -r) → U b s = W b d) :
    (index : ℝ) * (2 * Real.pi) =
      ((∑ i, (⌊-q false i / Real.pi⌋ - ⌊-q true i / Real.pi⌋) : ℤ) : ℝ) * (2 * Real.pi) +
        trineComplexBoundaryAngle (fun b t ↦ stripUnitaryComplexFrame (B b t))
          (fun b ↦ UnitaryGroup.continuous_toLinearIsometryEquiv.comp (B b).continuous) -
        2 * (∑ i, q true i) + 2 * ∑ i, q false i := by
  obtain ⟨_, _, _, θ, n, Γ, _, _, _, hθ, hSquared, hLeft, hRight, _, hDegree, hIndex⟩ := h
  obtain ⟨Θ, hΘs, hΘL, hΘR⟩ := exists_stripPlateauCompactification θ hθ.continuous
    (∑ i, q false i) ((∑ i, q true i) + (n : ℝ) * Real.pi) r hLeft hRight
  change Θ (0 : I) = ∑ i, q false i at hΘL
  change Θ (1 : I) = (∑ i, q true i) + (n : ℝ) * Real.pi at hΘR
  let F (b : Bool) (t : I) := stripUnitaryComplexFrame (B b t)
  have hF (b : Bool) : Continuous fun t ↦ (F b t : H →L[ℂ] H) :=
    UnitaryGroup.continuous_toLinearIsometryEquiv.comp (B b).continuous
  let β := (trineComplexBoundaryPhasePath (F false) (hF false)).mul
    (trineComplexBoundaryPhasePath (F true) (hF true)).inv
  have hRatio (s : ℝ) :
      Circle.exp (2 * θ s) = detCircle (U false s) ^ 2 * (detCircle (U true s) ^ 2)⁻¹ := by
    have hInverse : Circle.exp (2 * θ s) =
        (detCircle ((U false s)⁻¹ * U true s) ^ 2)⁻¹ := by
      rw [← hSquared, ← Circle.exp_neg]
      congr 1
      ring
    rw [hInverse]
    simp only [map_mul, map_inv, mul_pow, inv_pow, _root_.mul_inv_rev, inv_inv]
    exact mul_comm _ _
  have hLift : ∀ t, Circle.exp (2 * Θ t) = β t := by
    apply chordInterval_forall_of_ends_and_stripParameter (fun t ↦ Circle.exp (2 * Θ t) = β t)
    · change Circle.exp (2 * Θ 0) = complexFrameSquaredPhase (F false 0) *
        (complexFrameSquaredPhase (F true 0))⁻¹
      simp only [hΘL, F, complexFrameSquaredPhase_stripUnitary, hBL]
      have h := hRatio (-r)
      rw [hLeft (-r) le_rfl, hTail false false (-r) le_rfl,
        hTail true false (-r) le_rfl] at h
      exact h
    · change Circle.exp (2 * Θ 1) = complexFrameSquaredPhase (F false 1) *
        (complexFrameSquaredPhase (F true 1))⁻¹
      simp only [hΘR, F, complexFrameSquaredPhase_stripUnitary, hBR]
      have h := hRatio r
      rw [hRight r le_rfl, hTail false true r le_rfl,
        hTail true true r le_rfl] at h
      exact h
    · intro s
      change Circle.exp (2 * Θ (stripParameter s)) =
        complexFrameSquaredPhase (F false (stripParameter s)) *
          (complexFrameSquaredPhase (F true (stripParameter s)))⁻¹
      simp only [hΘs, F, complexFrameSquaredPhase_stripUnitary, hBs]
      exact hRatio s
  have hAngle := Circle.angleChange_eq_sub β
    (continuous_const.mul Θ.continuous) hLift
  rw [Circle.angleChange_mul, Circle.angleChange_inv] at hAngle
  simp only [Pi.mul_apply] at hAngle
  rw [hΘR, hΘL] at hAngle
  rw [hDegree] at hIndex
  change (index : ℝ) * (2 * Real.pi) =
    ((∑ i, (⌊-q false i / Real.pi⌋ - ⌊-q true i / Real.pi⌋) : ℤ) : ℝ) * (2 * Real.pi) +
      trineComplexBoundaryAngle F hF - 2 * (∑ i, q true i) + 2 * ∑ i, q false i
  rw [hIndex]
  push_cast
  change trineComplexBoundaryAngle F hF =
    2 * ((∑ i, q true i) + (n : ℝ) * Real.pi) - 2 * ∑ i, q false i at hAngle
  linarith

/-- The actual unfrozen compactified boundary frames, their literal end
planes, and the coherent full-index angle formula. The gauge relating them
to compactified unitary frames extends over the full square and is retained
with the identity on both complete chord faces. -/
def TrineSpatialCoherentBoundaryAngleRealization
    {ε : ℝ} (C : TrineChordEndNormalization ε)
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : Strip D input output} {T : StripProductTransport (trineSpatialIndexedMap u.map)}
    {k : Bool → Bool × Bool} (R : TrineSpatialHeightModelReadout u T k) (index : ℤ) : Prop :=
  ∃ (W : Bool → Bool → U₃) (F : Bool → I → H ≃L[ℂ] H)
    (hF : ∀ b, Continuous fun t ↦ (F b t : H →L[ℂ] H)),
    (∀ b d, (W b d : Mat).realImage = R.endPlanes (!d) b) ∧
    (∀ b s, (realSubspace (Fin 3)).map
      ((F b (stripParameter s)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = R.planes b s) ∧
    (∀ b, F b 0 = stripUnitaryComplexFrame (W b false)) ∧
    (∀ b, F b 1 = stripUnitaryComplexFrame (W b true)) ∧
    (∃ (G : I × I → H ≃L[ℂ] H) (B : Bool → C(I, U₃)),
      Continuous (fun q ↦ (G q : H →L[ℂ] H)) ∧
      (∀ t, G (0, t) = ContinuousLinearEquiv.refl ℂ H) ∧
      (∀ t, G (1, t) = ContinuousLinearEquiv.refl ℂ H) ∧
      (∀ b t, F b t = (stripUnitaryComplexFrame (B b t)).trans (G (t, edge b)).symm) ∧
      (∀ b, B b 0 = W b false) ∧ (∀ b, B b 1 = W b true)) ∧
    (index : ℝ) * (2 * Real.pi) =
      ((C.modalIndex (k true) - C.modalIndex (k false) : ℤ) : ℝ) * (2 * Real.pi) +
        trineComplexBoundaryAngle F hF -
        2 * (∑ i, C.angle (k false) i) + 2 * ∑ i, C.angle (k true) i

/-- Construct the full-square freezing gauge from the actual physical
projection decay, retain its original Fredholm index, and undo it in the
compactified boundary frames. In particular, decay on the whole closed
strip is constructed here, rather than inferred from boundary-edge decay. -/
theorem TrineSpatialHeightModelReadout.fredholm_coherentBoundaryAngle
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : Strip D input output} {T : StripProductTransport (trineSpatialIndexedMap u.map)}
    {k : Bool → Bool × Bool} (R : TrineSpatialHeightModelReadout u T k)
    {ε : ℝ} (C : TrineChordEndNormalization ε)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    {κ δ : ℝ} (hδ : 0 ≤ δ) (hδκ : δ < κ)
    (hTrans : ∀ out, Disjoint (R.endPlanes out false) (R.endPlanes out true))
    (hInv : ∀ (out : Bool) (η : ℝ), |η| < κ →
      (stripConstantPrincipal (stripEuclideanPrincipal 3) η (fun j _ ↦ R.endPlanes out j) 4).IsInvertible) :
    (stripConstantPrincipal (stripEuclideanPrincipal 3) δ R.planes 4).IsFredholm ∧
      TrineSpatialCoherentBoundaryAngleRealization C R
        (stripConstantPrincipal (stripEuclideanPrincipal 3) δ R.planes 4).index := by
  let A₀ := trineSpatialIndexNativeNormalizedFrame u.map T R.frame
  let form := trineSpatialEuclideanForm u.map T D
  have hform := trineSpatialEuclideanForm_apply u.map T D
  have hArea := trineSpatialIndexNativeNormalizedFrame_area_of_model
    u.map T R.frame form hform R.area
  have hSmooth : ContDiffOn ℝ ∞
      (trineSpatialIndexCylindricalReadout u.map T A₀) Floer.closedStrip := by
    refine R.smooth.congr fun z _ ↦ ?_
    change (trineMaslovSpatialReadout u.map T A₀
      (stripParameter z.1, chordParameter z.2)).toContinuousLinearMap = _
    rw [trineMaslovSpatialReadout_nativeNormalizedFrame]
  have hEnd (out j : Bool) : ∀ᶠ s in (if out then atBot else atTop : Filter ℝ),
      trineMaslovSpatialReadout u.map T A₀
        (stripParameter s, if j then chordFinish else chordStart) =
      trineMaslovSpatialReadout u.map T A₀
        (if out then chordStart else chordFinish, if j then chordFinish else chordStart) := by
    simpa only [A₀, trineMaslovSpatialReadout_nativeNormalizedFrame] using R.boundaryPlateau out j
  obtain ⟨hProj, hTail⟩ := trineSpatial_actualNormalizedProjectionData u T A₀ hCert hγ hDecay
    (fun out ↦ globalArcEndPoint (k out).1 (k out).2) ha hSmooth hEnd
  let Q := fun d j ↦ R.endPlanes (!d) j
  have hQLag (d j : Bool) : form.IsLagrangian (Q d j) :=
    trineSpatialIndexNormalizedLimitPlanes_lagrangian u.map T A₀ (trineMaslovStripSupport u)
      form hArea (!d) j
  have hPLag := trineMaslovNormalizedPlanes_lagrangian u.map T A₀
    (trineMaslovStripSupport u) form hArea
  have hFred := (R.fredholm_boundaryIndex hCert hγ hDecay ha hδ hδκ hTrans hInv).1
  obtain ⟨A, U, W, r, N, hr, _, hA, hAi, hAJ, hNear, hU, hUP, hW, hPlateau, hFU, hIU⟩ :=
    exists_stripEuclidean_movingBoundary_frame_index_with_uniformGauge form hform
      (trineMaslovStandard_compatible form hform) R.planes Q hPLag hQLag hProj
      hγ hTail hδ hFred
  have hPlanes (b d : Bool) :
      (C.frame (k (!d)) b : Mat).realImage = (W b d : Mat).realImage :=
    (C.planes_eq D hH input output u T k ha R (!d) b).trans (hW b d).symm
  have hInvW (d : Bool) (η : ℝ) (hη : |η| < κ) :
      (stripUnitaryPairOperator (fun b _ ↦ W b d) η).IsInvertible :=
    (stripUnitaryPairOperator_properties_of_boundaryFrames (fun b _ ↦ R.endPlanes (!d) b)
      (fun b _ ↦ W b d) (fun b _ ↦ hW b d) η).2.2.mp (hInv (!d) η hη)
  have hPhase := trineCoherentBoundaryPhaseIndexRealization_of_prescribedEnds
    U hU W (fun b d ↦ C.frame (k (!d)) b)
    (fun d ↦ C.leftFactor (k (!d))) (fun d ↦ C.rightFactor (k (!d)))
    (C.endAngles k) hPlanes (fun d ↦ C.factor (k (!d)))
    hδ hδκ hPlateau hInvW hFU
  rw [hIU] at hPhase
  obtain ⟨G, B, F, hG, _, hGL, hGR, hBs, hBL, hBR, hF, hFc, hFP, hFL, hFR⟩ :=
    exists_unfrozen_stripBoundaryFrames R.planes A hA.continuous hAi hAJ hγ hNear
      U (fun b ↦ continuous_induced_rng.2 (hU b).continuous) hUP W r hPlateau
  have hTail' (b d : Bool) (s : ℝ)
      (hs : if d then max r 1 ≤ s else s ≤ -(max r 1)) : U b s = W b d := by
    apply hPlateau b d s
    cases d
    · exact hs.trans (neg_le_neg (le_max_left r 1))
    · exact (le_max_left r 1).trans hs
  have hAngle := hPhase.compact_boundaryAngle B hBs hBL hBR hTail'
  let Bc (b : Bool) (t : I) := stripUnitaryComplexFrame (B b t)
  have hBc (b : Bool) : Continuous fun t ↦ (Bc b t : H →L[ℂ] H) :=
    UnitaryGroup.continuous_toLinearIsometryEquiv.comp (B b).continuous
  have hComp (b : Bool) (t : I) : Bc b t = (F b t).trans (G (t, edge b)) := by
    rw [hF]
    symm
    apply ContinuousLinearEquiv.ext
    funext x
    exact (G (t, edge b)).apply_symm_apply _
  have hUnfreeze := trineComplexBoundaryAngle_eq_of_square F Bc G hFc hBc hG hGL hGR hComp
  change trineComplexBoundaryAngle (fun b t ↦ stripUnitaryComplexFrame (B b t)) _ =
    trineComplexBoundaryAngle F hFc at hUnfreeze
  rw [hUnfreeze, C.modalDifference k] at hAngle
  refine ⟨hFred, W, F, hFc, hW, hFP, hFL, hFR,
    ⟨G, B, hG, hGL, hGR, hF, hBL, hBR⟩, ?_⟩
  simpa only [TrineChordEndNormalization.endAngles, Bool.not_false, Bool.not_true] using hAngle

/-- For one interval before the compatible datum, every supplied actual
physical index witness has constructed unfrozen boundary frames and the
coherent angle formula at that same index and weight. -/
theorem exists_trineHeight_family_uniform_actualIndex_boundaryAngle
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) (C : TrineChordEndNormalization ε) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ c : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint c.1 c.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
      (δ : ℝ), 0 < δ → δ < κ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
        (_hCert : ∀ i, SphereStripCertifiedTails
          (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
        (k : Bool → Bool × Bool)
        (_ha : ∀ (out : Bool) t, (if out then output else input).val t =
          globalArcEndPoint (k out).1 (k out).2)
        (R : TrineSpatialHeightModelReadout u T k) (index : ℤ),
        TrineSpatialCappedPhaseIndexRealization R δ index →
          TrineSpatialCoherentBoundaryAngleRealization C R index := by
  obtain ⟨κ, hκ, hEnd⟩ := exists_trineSpatial_heightFamily_uniformEndGap ε hε hπ
  obtain ⟨γ, hγ, hDecay⟩ :=
    exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  have hg : 0 < γ / 2 := half_pos hγ
  have hg' : γ / 2 < γ := half_lt_self hγ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ input output u T hCert k ha R index hPhase ↦ ?_⟩
  obtain ⟨hTrans, hInv⟩ := hEnd D hH input output u T k ha R
  have hAngle := (R.fredholm_coherentBoundaryAngle C hH hCert hg
    (hDecay D hH hRound input output u _ hg hg') ha hδ.le hδκ hTrans hInv).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hIndex, _⟩ := hPhase
  rwa [hIndex] at hAngle

/-- The coherent reference angles and one interval precede all data.
For every actual strip, the original nonlinear-section index and the
unfrozen boundary-angle realization are constructed together. -/
theorem exists_trineHeight_family_uniform_native_boundaryAngle
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ C : TrineChordEndNormalization ε, ∃ κ > (0 : ℝ),
      ∀ (D : StripData trineProductForm)
        (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
        (_hRound : ∀ c : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
          globalArcEndPoint c.1 c.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
            ∀ w : TangentSpace I₃ p,
              D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
        (δ : ℝ), 0 < δ → δ < κ →
        ∀ (input output : HamiltonianChord D globalTrine globalEquators)
          (u : Strip D input output),
          ∃ T : StripProductTransport (trineSpatialIndexedMap u.map),
            (∀ i, SphereStripCertifiedTails
              (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) ∧
            ∃ (R : TrineSpatialHeightModelReadout u T
                (trineHeightEndLabels ε hε hπ hH input output)) (index : ℤ),
              TrineSpatialSectionHasIndex u T δ index ∧
                TrineSpatialCoherentBoundaryAngleRealization C R index := by
  obtain ⟨C⟩ := exists_trineChordEndNormalization ε hε hπ
  obtain ⟨κ, hκ, hAngle⟩ :=
    exists_trineHeight_family_uniform_actualIndex_boundaryAngle ε hε hπ C
  obtain ⟨κ₀, hκ₀, hNative⟩ := exists_trineHeight_family_uniform_native_cappedPhase ε hε hπ
  refine ⟨C, min κ κ₀, lt_min hκ hκ₀,
    fun D hH hRound δ hδ hδκ input output u ↦ ?_⟩
  obtain ⟨T, hCert, R, index, hIndex, hPhase⟩ :=
    hNative D hH hRound δ hδ (hδκ.trans_le (min_le_right _ _)) input output u
  exact ⟨T, hCert, R, index, hIndex,
    hAngle D hH hRound δ hδ (hδκ.trans_le (min_le_left _ _)) input output u T hCert
      (trineHeightEndLabels ε hε hπ hH input output)
      (trineHeightEndLabels_apply ε hε hπ hH input output) R index hPhase⟩

end JainFirst.Pairwise.TrineAmbient
