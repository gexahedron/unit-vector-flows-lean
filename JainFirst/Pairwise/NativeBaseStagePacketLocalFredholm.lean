module

public import JainFirst.Pairwise.NativeBaseStagePacketEndInverse
public import JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex
public import JainFirst.Pairwise.TrineKleinHilbertHeightFamily
import all JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex
import all JainFirst.Pairwise.TrineSpatialIndexLimitPlaneGeometry
import all JainFirst.Pairwise.TrineSpatialMaslovPlaneReadout
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-! The original packet's two actual end gaps imply Fredholmness at the
weight already selected, before any use of isolation. In particular the
same strip and certified transport can be used to compare against the
literal centered factors of the base product. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Module Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology unitInterval

namespace JainFirst.Pairwise.NativeBaseStage

open Floer Floer.V4 TrineAmbient NativeInterface.V2
open Native.StripAnalysis Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "side" out:max => (ite (out = true) chordStart chordFinish : ChordInterval)
local notation "edge" b:max => (ite (b = true) chordFinish chordStart : ChordInterval)
local notation "J₀" => triangleProductStructure
attribute [local instance] complexEuclideanRealInnerProduct
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  {u : Strip D input output} {T : StripProductTransport (trineSpatialIndexedMap u.map)}
  {k : Bool → Bool × Bool} (R : TrineSpatialHeightModelReadout u T k)

local notation "A" => trineSpatialIndexNativeNormalizedFrame u.map T R.frame

/-- Identify the original recorded coercive frame with the canonical
normalized limiting planes by a constant map, with the original forward
flow differential cancelling the exact inverse flow on the end face. -/
theorem trineHeight_normalizedEnd_isInvertible_of_recordedGap
    (ε : ℝ) (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    (out : Bool) (hTrans : Disjoint (R.endPlanes out false) (R.endPlanes out true))
    {gap δ : ℝ} (hδ : 0 ≤ δ) (hδgap : δ < gap)
    (hEnd : EndSpectralRealization D (trineArcBrane false) (trineArcBrane true)
      (chordFlow D 0) (if out then output else input) gap) :
    (stripConstantPrincipal (stripEuclideanPrincipal 3) δ
      (fun b _ ↦ R.endPlanes out b) 4).IsInvertible := by
  let g := if out then output else input
  let a := globalArcEndPoint (k out).1 (k out).2
  let P := R.endPlanes out
  let E := trineSpatialRoundPointCoordinates a
  let form := trineSpatialEuclideanForm u.map T D
  have hform := trineSpatialEuclideanForm_apply u.map T D
  have hArea := trineSpatialIndexNativeNormalizedFrame_area_of_model
    u.map T R.frame form hform R.area
  have hLag (b : Bool) : form.IsLagrangian (P b) :=
    trineSpatialIndexNormalizedLimitPlanes_lagrangian u.map T A (trineMaslovStripSupport u)
      form hArea out b
  have hRank (b : Bool) : finrank ℝ (P b) = 3 := by
    have h := (hLag b).two_mul_finrank
    have hDim : finrank ℝ H = 2 * 3 := by
      rw [finrank_real_eq_two_mul_finrank_complex]
      simp
    omega
  have hIso (b : Bool) (x : H) (hx : x ∈ P b) (y : H) (hy : y ∈ P b) :
      (inner ℂ x y).im = 0 :=
    (hform x y).trans (SymplecticForm.isIsotropic_iff.mp (hLag b).isIsotropic x hx y hy)
  obtain ⟨hFlow, frame, Jt, F₀, F₁, hFrame, hJframe, hF₀, hF₁, hGap⟩ := hEnd
  let F (b : Bool) := if b then F₁ else F₀
  let C : H ≃L[ℝ] Fibre := E.symm.trans (frame 0)
  let B (t : ℝ) := chordFlowTangentTransport D ambientForm_nondegenerate (g.val chordStart) t
  have hA (t : ChordInterval) (w : Fibre) : A (side out, t) w = E ((B t).symm w) := by
    have ht : chordFlow D 0 (t : ℝ) (g.val chordStart) = g.val t :=
      chord_eq_flow D ambientForm_nondegenerate g t
    rw [R.native_endFormula]
    change E (mfderiv I₃ I₃ (chordFlow D (t : ℝ) 0) a w) = E ((B t).symm w)
    rw [chordFlowTangentTransport_symm_apply, ht, ha out t]
  have hFrame' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (w : Fibre) :
      frame t (B t w) = frame 0 w := by
    have hCast (p q : TrineProduct) (v : Fibre) : (tangentSpaceCast I₃ p q v : Fibre) = v := rfl
    simpa only [B, g, chordFlowTangentTransport_apply, hCast] using hFrame t ht w
  have hBrane (b : Bool) (w : Fibre) :
      frame (edge b : ℝ) w ∈ F b ↔ (trineArcBrane b).TangentAt (g.val (edge b)) w := by
    have h0 : chordParameter 0 = chordStart := projIcc_of_mem zero_le_one chordStart.property
    have h1 : chordParameter 1 = chordFinish := projIcc_of_mem zero_le_one chordFinish.property
    cases b
    · change frame 0 w ∈ F₀ ↔ (trineArcBrane false).TangentAt (g.val chordStart) w
      have h := congrArg (fun t : ChordInterval ↦
        (trineArcBrane false).TangentAt (g.val t) w) h0
      exact (hF₀ w).trans (iff_of_eq h)
    · change frame 1 w ∈ F₁ ↔ (trineArcBrane true).TangentAt (g.val chordFinish) w
      have h := congrArg (fun t : ChordInterval ↦
        (trineArcBrane true).TangentAt (g.val t) w) h1
      exact (hF₁ w).trans (iff_of_eq h)
  have hCorner (b : Bool) : u.map (side out, edge b) = g.val (edge b) := by
    cases out
    · exact u.atInput (edge b)
    · exact u.atOutput (edge b)
  have hc (b : Bool) (x : H) : C x ∈ F b ↔ x ∈ P b := by
    let t := edge b
    have ht : (t : ℝ) ∈ Icc (0 : ℝ) 1 := t.property
    have hAx : (A (side out, t)).symm x = B t (E.symm x) := by
      apply (A (side out, t)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, hA, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.apply_symm_apply]
    have hCx : C x = frame t (B t (E.symm x)) := (hFrame' t ht _).symm
    have hMem := trineSpatialIndexNormalizedLimitPlanes_mem u.map T A
      (trineMaslovStripSupport u) out b x
    change x ∈ P b ↔ (trineArcBrane b).TangentAt (u.map (side out, t)) ((A (side out, t)).symm x) at hMem
    rw [hAx, hCorner b] at hMem
    rw [hCx, hBrane]
    exact hMem.symm
  have hMap (b : Bool) : (P b).map C.toLinearMap = F b := by
    ext x
    rw [Submodule.mem_map_equiv (e := C.toLinearEquiv)]
    change C.symm x ∈ P b ↔ x ∈ F b
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using (hc b (C.symm x)).symm
  obtain ⟨_, _, haU, hRoundAt⟩ := hRound (k out)
  have hJ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : H) :
      Jt t (C x) = C (stripEuclideanPrincipal 3 x) := by
    let w := E.symm x
    have hx : E.symm (stripEuclideanPrincipal 3 x) = J₀ a w := by
      apply E.injective
      rw [E.apply_symm_apply]
      change (AlmostComplexStructure.ofComplexModule H) x = E (J₀ a w)
      rw [AlmostComplexStructure.ofComplexModule_apply, trineSpatialRoundPointCoordinates_complex]
      change Complex.I • x = Complex.I • E (E.symm x)
      rw [E.apply_symm_apply]
    have hp : g.val (chordParameter t) = a := ha out (chordParameter t)
    have hp₀ : g.val chordStart = a := ha out chordStart
    have hp' : chordFlow D 0 t a = a := by
      rw [← hp₀, ← hFlow t ht]
      exact hp.trans hp₀.symm
    have hJ' : D.complexStructure.tangentEndomorphism (t, g.val (chordParameter t)) (B t w) =
        B t (J₀ a w) := by
      rw [hp, hRoundAt t ht a haU]
      have hB (v : Fibre) : (B t v : Fibre) = (mfderiv I₃ I₃ (chordFlow D 0 t) a v : Fibre) := by
        let read (p : TrineProduct) : Fibre := mfderiv I₃ I₃ (chordFlow D 0 t) p v
        have hStart : (B t v : Fibre) = read (g.val chordStart) :=
          chordFlowTangentTransport_apply D ambientForm_nondegenerate (g.val chordStart) t v
        exact hStart.trans (congrArg read hp₀)
      rw [hB w, hB (J₀ a w)]
      have h := prescribedHeight_chordFlow_roundStructure D ε hH 0 t a w
      rwa [hp'] at h
    change Jt t (frame 0 w) = frame 0 (E.symm (stripEuclideanPrincipal 3 x))
    rw [hx, ← hFrame' t ht w, hJframe t ht, hJ', hFrame' t ht]
  exact normalizedEnd_isInvertible_of_recordedGap (n := 2) P hRank hIso hTrans C Jt F
    hMap hJ hGap hδ hδgap

/-- The actual local native spatial index exists for every supplied
certified transport of the original strip, at any weight admitted by the
original pair. This needs no uniform small-weight selector. -/
theorem trineHeight_actualIndex_of_pairAcceptance
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (F : TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)
    {δ : ℝ} {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    {i o : HamiltonianChord (F.data aL) globalTrine globalEquators}
    (u : Strip (F.data aL) i o) (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (hCert : ∀ j, SphereStripCertifiedTails (stripSphereCoordinate (trineSpatialIndexedMap u.map) j)
      (T.coords j).matrix) :
    ∃ n : ℤ, TrineSpatialSectionHasIndex u T δ n := by
  let D := F.data aL
  let k := trineHeightEndLabels ε hε hπ (F.height aL) i o
  have ha := trineHeightEndLabels_apply ε hε hπ (F.height aL) i o
  obtain ⟨_, hδ, _, _, _, _, hND, hEnd, hDecay, _, _⟩ := hAcc
  obtain ⟨γ, hδγ, _, hDecay'⟩ := (hDecay i o).exists_rate
  have hγ := hδ.trans hδγ
  have hD := hDecay' u
  obtain ⟨R⟩ := exists_trineSpatial_heightReadout u T ε (F.height aL) k ha
    (F.roundEnds aL) hCert hγ hD
  let A₀ := trineSpatialIndexNativeNormalizedFrame u.map T R.frame
  let E (out : Bool) := trineSpatialRoundPointCoordinates (globalArcEndPoint (k out).1 (k out).2)
  have hE (out : Bool) (t : ChordInterval) (w : Fibre) : A₀ (side out, t) w =
      E out (mfderiv I₃ I₃ (chordFlow D (t : ℝ) 0) ((if out then o else i).val t) w) := by
    rw [ha]
    exact R.native_endFormula out t w
  have hTrans (out : Bool) : Disjoint (R.endPlanes out false) (R.endPlanes out true) :=
    (trineSpatialIndexLimitPlanes_isCompl_of_nativeNondegenerate u T A₀ hND E hE out).disjoint
  have hInv (out : Bool) : (stripConstantPrincipal (stripEuclideanPrincipal 3) δ
      (fun b _ ↦ R.endPlanes out b) 4).IsInvertible := by
    have h := hEnd (if out then o else i)
    exact trineHeight_normalizedEnd_isInvertible_of_recordedGap R ε (F.height aL)
      (F.roundEnds aL) ha out (hTrans out) hδ.le h.1.2 h.2
  let form := trineSpatialEuclideanForm u.map T D
  have hform := trineSpatialEuclideanForm_apply u.map T D
  have hArea := trineSpatialIndexNativeNormalizedFrame_area_of_model
    u.map T R.frame form hform R.area
  have hSmooth : ContDiffOn ℝ ∞ (trineSpatialIndexCylindricalReadout u.map T A₀) Floer.closedStrip := by
    refine R.smooth.congr fun z _ ↦ ?_
    change (trineMaslovSpatialReadout u.map T A₀
      (stripParameter z.1, chordParameter z.2)).toContinuousLinearMap = _
    rw [trineMaslovSpatialReadout_nativeNormalizedFrame]
  have hPlateau (out b : Bool) : ∀ᶠ s in (if out then atBot else atTop : Filter ℝ),
      trineMaslovSpatialReadout u.map T A₀ (stripParameter s, edge b) =
        trineMaslovSpatialReadout u.map T A₀ (side out, edge b) := by
    simpa only [A₀, trineMaslovSpatialReadout_nativeNormalizedFrame] using R.boundaryPlateau out b
  obtain ⟨hProj, hTail⟩ := trineSpatial_actualNormalizedProjectionData u T A₀ hCert hγ hD
    (fun out ↦ globalArcEndPoint (k out).1 (k out).2) ha hSmooth hPlateau
  let Q := fun d b ↦ R.endPlanes (!d) b
  have hQLag (d b : Bool) : form.IsLagrangian (Q d b) :=
    trineSpatialIndexNormalizedLimitPlanes_lagrangian u.map T A₀ (trineMaslovStripSupport u)
      form hArea (!d) b
  have hPLag := trineMaslovNormalizedPlanes_lagrangian u.map T A₀
    (trineMaslovStripSupport u) form hArea
  let M := trineSpatial_euclideanEndModel_of_projectionDecay_and_endInverses (n := 2)
    form hform R.planes Q hPLag hQLag hProj (fun d ↦ hTrans (!d)) γ hγ hTail δ hδ.le
    (fun d ↦ hInv (!d))
  have hFred := M.fredholm
  rw [R.planes_eq_heightImagePlanes] at hFred
  have hRnd (out : Bool) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (w : Fibre) :
      D.complexStructure.tangentEndomorphism (t, globalArcEndPoint (k out).1 (k out).2) w =
        J₀ (globalArcEndPoint (k out).1 (k out).2) w := by
    obtain ⟨_, _, hp, hJ⟩ := F.roundEnds aL (k out)
    exact hJ t (Ioo_subset_Icc_self ht) _ hp w
  exact ⟨_, trineSpatial_heightSection_has_normalizedIndex u T ε (F.height aL) hCert hγ hD
    k ha hRnd R.frame R.smooth R.complex R.plateau hδ hFred⟩

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.trineHeight_normalizedEnd_isInvertible_of_recordedGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.trineHeight_normalizedEnd_isInvertible_of_recordedGap

/-- info: 'JainFirst.Pairwise.NativeBaseStage.trineHeight_actualIndex_of_pairAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.trineHeight_actualIndex_of_pairAcceptance
