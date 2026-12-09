module

public import JainFirst.Unconditional.Polygon.Index.StripCappedWinding
public import JainFirst.Unconditional.Polygon.Index.AmbientMaslov
public import JainFirst.Unconditional.Polygon.Index.ChordCapGeometry
public import JainFirst.Unconditional.Polygon.Index.StripPhysicalFrame
public import JainFirst.Unconditional.Polygon.Index.StripPhaseReadback
import all JainFirst.Unconditional.Polygon.Index.StripCappedWinding
import all JainFirst.Unconditional.Polygon.Index.AmbientMaslov
import all JainFirst.Unconditional.Polygon.Index.ChordCapGeometry
import all JainFirst.Unconditional.Polygon.Index.ReferenceChordCaps
import all JainFirst.Unconditional.Polygon.Index.StripPhysicalFrame
import all JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianIntertwining
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import JainFirst.Floer.V4.PairExistence.StripTransportConstantEnd
import all JainFirst.Floer.V4.PairExistence.ChordEndRealization
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A complex frame on the compact strip that reads the exact excision planes. -/

public noncomputable section

open Complex Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.Polygon.Index

open Floer Floer.V4 NativeInterface NativeInterface.V2 NativeInterface.V2.MarkedAffineSplice
  Native.StripAnalysis Native.Slice.Block Caps Caps.Degree Torus AffineEndRadiiCaps

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
  {φ : ∀ v, Fin 3 ≃ G.Incident v} {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "S" => ChordInterval × ChordInterval
local notation "Cplx" => (D → ℂ)
local notation "rank" => Fintype.card D
local notation "Vec" => (Fin rank → ℂ)
local notation "H" => EuclideanSpace ℂ (Fin rank)
local notation "pair" => selectedPair G φ X Y
local notation "height" => roundGraphHeightPairData G φ X Y
local notation "L" a:max => V2.decoratedLabels G a
local notation "edge" d:max => (ite (d = true) chordFinish chordStart)

variable {input output : HamiltonianChord (selectedPair G φ X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  {m : ℕ} {d : Domain m} {hm : 1 ≤ m} {R₀ : AffineEndRadii d hm}
  {u : Floer.Strip (selectedPair G φ X Y) input output}
  {ref : ∀ b : Bool, ChordCapModel G φ X Y (selectedPair G φ X Y)
    (if b then input else output)} (C : StripCappingData G φ u ref R₀)

local notation "u₀" => HeightGraphStripMap.ofStrip G X Y u
local notation "w" => heightGraphStripStraightenedMap G X Y φ u₀
local notation "g" b:max => (ite (b = true) input output)
local notation "gh" b:max =>
  roundGraphHeightChordOfSameHamiltonian G φ X Y pair (selectedPair_hamiltonian G φ X Y) (g b)

local notation "j" => stripComplexReindex E
local notation "jℝ" => stripRealReindex E
local notation "JH" => AlmostComplexStructure.ofComplexModule H
local notation "JV" => AlmostComplexStructure.ofComplexModule Vec

private theorem exists_stripBraneParameter (b : Bool) (x : L (if b then Y else X)) :
    ∃ z : (graphBranes G φ (V2.decoration (if b then Y else X))).carrier,
      (graphBranes G φ (V2.decoration (if b then Y else X))).embedding z = x.val := by
  change x.val ∈ (graphBranes G φ (V2.decoration (if b then Y else X))).support
  rw [graphBranes_support]
  exact x.property

/-- The parameter of a point in the actual graph brane. -/
def stripBraneParameter (b : Bool) (x : L (if b then Y else X)) :
    (graphBranes G φ (V2.decoration (if b then Y else X))).carrier :=
  (exists_stripBraneParameter (φ := φ) b x).choose

theorem stripBraneParameter_image (b : Bool) (x : L (if b then Y else X)) :
    (graphBranes G φ (V2.decoration (if b then Y else X))).embedding
      (stripBraneParameter (φ := φ) b x) = x.val :=
  (exists_stripBraneParameter (φ := φ) b x).choose_spec
/-- The transported model plane is the actual tangent space of the side
brane, in the round complex coordinates. -/
private theorem map_roundGraphSpatialPlanes_complex
    (b : Bool) (s : ℝ)
    (x : L (if b then Y else X))
    (hx : x.val = u.map (stripParameter s, edge b)) :
    let q := (stripParameter s, edge b)
    let K := (roundGraphPhysicalTangentFrame G φ u₀ C.transport q).trans
      ((potentialSphereCoordinates D).mfderivToContinuousLinearEquiv (by simp) (u.map q))
    (roundGraphSpatialPlanes G φ u₀ C.transport b s).map K.toLinearMap =
      graphBraneComplexPlane G φ (if b then Y else X) (stripBraneParameter (φ := φ) b x) := by
  intro q K
  let y := stripBraneParameter (φ := φ) b x
  let B := graphBranes G φ (V2.decoration (if b then Y else X))
  have hy : B.embedding y = u.map q := by
    exact (stripBraneParameter_image (φ := φ) b x).trans hx
  let B₀ := roundGraphPhysicalTangentFrame G φ u₀ C.transport q
  let e := (potentialSphereCoordinates D).mfderivToContinuousLinearEquiv (by simp) (u.map q)
  have he (v : TangentSpace Iₛ (u.map q)) :
      e v = mfderiv Iₛ 𝓘(ℝ, Cplx) (potentialSphereCoordinates D) (u.map q) v :=
    DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe
      (potentialSphereCoordinates D) (by simp)) v
  have hB := (graphBranes_embedded G φ (V2.decoration (if b then Y else X))).1
  have hj := (graphBranes_embedded G φ (V2.decoration (if b then Y else X))).2.1.injective
  have hder := mfderiv_comp y
    (((potentialSphereCoordinates D).contMDiff (B.embedding y)).mdifferentiableAt (by simp))
    ((hB y).mdifferentiableAt (by simp))
  rw [graphBraneComplexPlane, hder]
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    have ht := (roundGraphPhysicalTangentFrame_boundary G φ u₀ C.transport b s v).mp hv
    have ht' : (B₀ v : Fibre) ∈ (B.tangent y : Submodule ℝ Fibre) :=
      (tangentAt_iff_mem_tangent B hj y hy (B₀ v)).mp ht
    obtain ⟨a, ha⟩ := ht'
    exact ⟨a, by change _ = e (B₀ v); rw [he, ← ha, hy]; rfl⟩
  · rintro ⟨a, rfl⟩
    let v := B₀.symm (mfderiv B.model Iₛ B.embedding y a)
    have hV : B₀ v = mfderiv B.model Iₛ B.embedding y a := B₀.apply_symm_apply _
    refine ⟨v, (roundGraphPhysicalTangentFrame_boundary G φ u₀ C.transport b s v).mpr ?_, ?_⟩
    · change B.TangentAt (u.map q) (B₀ v)
      rw [tangentAt_iff_mem_tangent B hj y hy, hV]
      exact ⟨a, rfl⟩
    · change e (B₀ v) = _
      rw [he, hV, ← hy]
      rfl

/-- A single complex frame over the filled strip simultaneously reads its
plateau side planes and the physical common caps at the two chords. -/
theorem exists_stripAdaptedRoundFrame :
    ∃ B : S → Cplx ≃L[ℂ] Cplx,
      (∀ v, Continuous (fun q : S ↦ (⟨u.map q, B q v⟩ :
        (roundComplexTangentCore D).TotalSpace))) ∧
      (∀ (b : Bool) (s : ℝ) (x : L (if b then Y else X)),
        x.val = u.map (stripParameter s, edge b) →
        (((C.sidePath b).plane (s / C.rate)).map (jℝ).symm.toLinearMap).map
          (((B (stripParameter s, edge b)).toLinearEquiv : Cplx →ₗ[ℂ] Cplx).restrictScalars ℝ) =
          graphBraneComplexPlane G φ (if b then Y else X) (stripBraneParameter (φ := φ) b x)) ∧
      ∀ (b : Bool) (t : ChordInterval),
        (((C.chordPath b).plane (chordCapTime t)).map (jℝ).symm.toLinearMap).map
          (((B (edge b, t)).toLinearEquiv : Cplx →ₗ[ℂ] Cplx).restrictScalars ℝ) =
          (referenceChordCapModel G φ X Y (gh b)).model.lowerPlane.map
            ((referenceChordCapModel G φ X Y (gh b)).complexCoordinatesFrame t).toLinearMap := by
  obtain ⟨κ, hκ, N, _, hNear⟩ := C.correction_decay
  obtain ⟨K, hSide, hEnds, hKJ, hKI⟩ := exists_stripCompactEdgeGauge
    ((JH).toLinearMap.toContinuousLinearMap) C.correction C.correction_smooth.continuous
    C.correction_complex C.correction_small hκ hNear
  let A (q : S) : H ≃L[ℝ] H := Classical.choose (hKI q)
  have hA (q : S) : (A q).toContinuousLinearMap = K q := Classical.choose_spec (hKI q)
  have hInv (q : S) : ((A q).symm : H →L[ℝ] H) = (K q).inverse := by
    rw [← hA, ContinuousLinearMap.inverse_equiv]
  have hInvC : Continuous (fun q : S ↦ ((A q).symm : H →L[ℝ] H)) := by
    simp_rw [hInv]
    exact continuous_iff_continuousAt.2 (fun q ↦
      ((hKI q).contDiffAt_map_inverse (n := ∞)).continuousAt.comp
         K.continuous.continuousAt)
  have hAJ (q : S) (v : H) : (A q).symm (JH v) = JH ((A q).symm v) := by
    apply (A q).injective
    rw [(A q).apply_symm_apply]
    have h := hKJ q ((A q).symm v)
    rw [← hA] at h
    change A q (JH ((A q).symm v)) = JH (A q ((A q).symm v)) at h
    rw [h, (A q).apply_symm_apply]
  let e := C.euclidean
  let eP := stripEuclideanProductEquiv rank
  have he (v : Fibre) : e (StripProductTransport.modelStructure (u := w) v) = JH (e v) :=
    C.principal_intertwines v
  have heP (v : H) : eP (JH v) = Complex.I • eP v := by
    change eP (capJ JH v) = Complex.I • eP v
    rw [show eP (capJ JH v) = scalarStripDiagonalPrincipal (eP v) from
      stripEuclideanProductEquiv_intertwines rank v, scalarStripDiagonalPrincipal_apply]
  let H₁ (q : S) := ((((jℝ).trans eP.symm).trans (A q).symm).trans e.symm)
  let der (q : S) : TangentSpace Iₛ (u.map q) ≃L[ℝ] Cplx :=
    (potentialSphereCoordinates D).mfderivToContinuousLinearEquiv (by simp) (u.map q)
  have hDer (q : S) (v : Fibre) :
      der q v = mfderiv Iₛ 𝓘(ℝ, Cplx) (potentialSphereCoordinates D) (u.map q) v :=
    DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe
      (potentialSphereCoordinates D) (by simp) (x := u.map q)) v
  let H₂ (q : S) : Fibre ≃L[ℝ] Cplx :=
    (roundGraphPhysicalTangentFrame G φ u₀ C.transport q).trans (der q)
  let T (q : S) : Cplx ≃L[ℝ] Cplx := (H₁ q).trans (H₂ q)
  have hT (q : S) (v : Cplx) : T q (Complex.I • v) = Complex.I • T q v := by
    have hh (z : H) : e.symm (JH z) = StripProductTransport.modelStructure (u := w) (e.symm z) := by
      apply e.injective
      rw [e.apply_symm_apply, he, e.apply_symm_apply]
    have hhP (z : Vec) : eP.symm (Complex.I • z) = JH (eP.symm z) := by
      apply eP.injective
      rw [eP.apply_symm_apply, heP, eP.apply_symm_apply]
    let B₀ := roundGraphPhysicalTangentFrame G φ u₀ C.transport q
    let eD := der q
    let z := j v
    change eD (B₀ (e.symm ((A q).symm (eP.symm (j (Complex.I • v)))))) =
      Complex.I • eD (B₀ (e.symm ((A q).symm (eP.symm z))))
    rw [map_smul, hhP, hAJ, hh, roundGraphPhysicalTangentFrame_intertwines]
    change der q _ = Complex.I • der q _
    simp only [hDer]
    exact roundComplexCoordinates_mfderiv_I D (u.map q) _
  let B (q : S) : Cplx ≃L[ℂ] Cplx := complexEquivOfCommute (T q).toLinearMap (hT q) (T q).injective
  have hBT (q : S) :
      ((B q).toLinearEquiv : Cplx →ₗ[ℂ] Cplx).restrictScalars ℝ = (T q).toLinearMap := rfl
  refine ⟨B, fun v ↦ ?_, fun b s x hx ↦ ?_, fun b t ↦ ?_⟩
  · let z : C(S,Fibre) := ⟨fun q ↦ H₁ q v,
      e.symm.continuous.comp (hInvC.clm_apply continuous_const)⟩
    apply (roundComplexTangentCore_continuous_mfderiv D u.map
      (fun q ↦ roundGraphPhysicalTangentFrame G φ u₀ C.transport q (z q))
      (continuous_roundGraphPhysicalTangentFrame G φ u₀ C.transport z)).congr
    intro q
    change (⟨u.map q, mfderiv Iₛ 𝓘(ℝ, Cplx) (potentialSphereCoordinates D) (u.map q)
      (roundGraphPhysicalTangentFrame G φ u₀ C.transport q (z q))⟩ :
        (roundComplexTangentCore D).TotalSpace) =
      ⟨u.map q, der q (roundGraphPhysicalTangentFrame G φ u₀ C.transport q (z q))⟩
    rw [hDer]
  · let q := (stripParameter s, edge b)
    have hr : C.rate ≠ 0 := (zero_lt_one.trans_le C.rate_pos).ne'
    have hRate : C.rate * (s / C.rate) = s := mul_div_cancel₀ _ hr
    have hK : (A q).toLinearMap = (C.correction (s, if b then 1 else 0)).toLinearMap :=
      congrArg ContinuousLinearMap.toLinearMap ((hA q).trans (hSide s b))
    have h := C.sidePath_plane b (s / C.rate)
    rw [hRate, ← hK] at h
    rw [h, hBT, ← Submodule.map_comp, ← Submodule.map_comp, ← Submodule.map_comp,
      ← Submodule.map_comp]
    have hComp : ((((T q).toLinearMap ∘ₗ (jℝ).symm.toLinearMap) ∘ₗ eP.toLinearMap) ∘ₗ
          (A q).toLinearMap) ∘ₗ e.toLinearMap = (H₂ q).toLinearMap := by
      apply LinearMap.ext
      intro v
      change H₂ q (e.symm ((A q).symm (eP.symm
        (jℝ ((jℝ).symm (eP (A q (e v)))))))) = H₂ q v
      rw [(jℝ).apply_symm_apply, eP.symm_apply_apply, (A q).symm_apply_apply, e.symm_apply_apply]
    rw [hComp]
    exact map_roundGraphSpatialPlanes_complex C b s x hx
  · let q := (edge b, t)
    let q₀ := (edge b, stripTransportMidpoint)
    let r := (ref b).toHeight (selectedPair_hamiltonian G φ X Y)
    let p₀ := (g b).val chordStart
    let F := (roundGraphRotationChartEquiv G φ u₀ C.transport (ref b).chart q₀
      ((C.endPoint b stripTransportMidpoint).symm ▸ (ref b).mem_source)).symm.trans (e.trans eP)
    have hA₁ : A q = ContinuousLinearEquiv.refl ℝ H := by
      apply ContinuousLinearEquiv.ext
      funext v
      change ((A q).toContinuousLinearMap) v = v
      rw [hA]
      cases b
      · exact DFunLike.congr_fun (hEnds t).1 v
      · exact DFunLike.congr_fun (hEnds t).2 v
    have hu : u.map q = (gh b).val t := by
      cases b
      · exact u.atOutput t
      · exact u.atInput t
    let chart₀ : Fibre ≃L[ℝ] Fibre := partialChartFrame (ref b).chart (w q₀)
      ((C.endPoint b stripTransportMidpoint).symm ▸ (ref b).mem_source)
    let rot₀ : Fibre ≃L[ℝ] Fibre := C.transport.tangentFromModel q₀
    let chartStart : Fibre ≃L[ℝ] Fibre := partialChartFrame r.chart p₀ r.mem_source
    have hChart : chart₀ = chartStart :=
      SpatialStripTube.partialChartFrame_eq_of_point_eq _ _ _ (C.endPoint b stripTransportMidpoint)
    have hFrame (z : Fibre) :
        (roundGraphPhysicalTangentFrame G φ u₀ C.transport q
          (e.symm (eP.symm (F z))) : Fibre) =
        (chordFlowTangentTransport height (sphereProductForm_isSymplectic D).isNondegenerate p₀ t
          (chartStart.symm z) : Fibre) := by
      have hConst := stripProductTransport_tangentFromModel_const_end w C.transport C.certified b
        (C.endPoint b) t stripTransportMidpoint (e.symm (eP.symm (F z)))
      have hMid : rot₀ (e.symm (eP.symm (F z))) = chart₀.symm z := by
        change rot₀ (e.symm (eP.symm (eP (e (rot₀.symm (chart₀.symm z)))))) = _
        rw [eP.symm_apply_apply, e.symm_apply_apply, rot₀.apply_symm_apply]
      have hArg : (C.transport.tangentFromModel q (e.symm (eP.symm (F z))) : Fibre) = chartStart.symm z :=
        hConst.trans (hMid.trans (congrArg (fun (A₁ : Fibre ≃L[ℝ] Fibre) ↦ A₁.symm z) hChart))
      change (chordFlowTangentTransport height (sphereProductForm_isSymplectic D).isNondegenerate
        (w q) t (C.transport.tangentFromModel q (e.symm (eP.symm (F z)))) : Fibre) = _
      exact congrArg₂ (fun (x : D → UnitSphere) (v : Fibre) ↦
        (chordFlowTangentTransport height (sphereProductForm_isSymplectic D).isNondegenerate x t v : Fibre))
        (C.endPoint b t) hArg
    have hComp : ((T q).toLinearMap ∘ₗ (jℝ).symm.toLinearMap) ∘ₗ F.toLinearMap =
        (r.complexCoordinatesTransport t).toLinearMap := by
      apply LinearMap.ext
      intro z
      change der q (roundGraphPhysicalTangentFrame G φ u₀ C.transport q
        (e.symm ((A q).symm (eP.symm (jℝ ((jℝ).symm (F z))))))) =
        (r.complexCoordinatesTransport t) z
      rw [(jℝ).apply_symm_apply, hA₁, ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply]
      rw [hDer]
      have hMove := congrArg₂ (fun (x : D → UnitSphere) (v : Fibre) ↦
        (mfderiv Iₛ 𝓘(ℝ, Cplx) (potentialSphereCoordinates D) x v : Cplx)) hu (hFrame z)
      refine hMove.trans ?_
      exact (DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe
        (potentialSphereCoordinates D) (by simp) (x := (gh b).val t)) _).symm
    rw [C.chordPath_plane, hBT, ← Submodule.map_comp, ← Submodule.map_comp]
    change ((ref b).graphCap.plane (chordCapTime t)).map
      (((T q).toLinearMap ∘ₗ (jℝ).symm.toLinearMap) ∘ₗ F.toLinearMap) = _
    rw [hComp]
    change (r.graphCap.plane (chordCapTime t)).map (r.complexCoordinatesTransport t).toLinearMap = _
    rw [← r.complexCoordinatesFrame_plane]
    exact r.capCoordinates_plane_eq (referenceChordCapModel G φ X Y (gh b)) t

end JainFirst.Unconditional.Polygon.Index
