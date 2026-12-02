module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.OrientedCover
public import JainFirst.Unconditional.Polygon.Caps.Excision.GluedLoop
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonSymplecticFrame
public import JainFirst.NativeInterface.V2.GraphPolygonAmbientCoefficientGuard
public import JainFirst.Floer.V4.PairExistence.StripCompactBraneFrame
public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordDegree
public import JainFirst.Floer.V4.PairExistence.RoundGraphUntwistedFrameRaw
public import JainFirst.Floer.V4.PairExistence.SpatialGramInverse
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordDegree

/-!
# Brane-oriented frames of the polygon planes along a side (CD-5, step S)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11h–§11l: along a side of the polygon the boundary planes are
the (linearized) tangent planes of an ORIENTED brane, so they carry a continuous orientation.

The polygon planes `polygonPlanes M i w` are the preimages, under the rotation tangent
`graphPolygonRotationTangent (u 0) (rotation w)`, of the tangent planes of the brane `B_i` at `u w`
(`GraphPolygonReferenceField.planes_mem`). Reading everything in the ambient space `Dt → ℝ³`:

* `loopAmb M w := fiberDerivative (graphPolygonTransportAmbient …) (M.A.features w, 0)`, continuous on the surface
  (`continuousOn_loopAmb`) and equal to `dι ∘ rotationTangent` (`loopAmb_eq`), injective;
* `LoopBraneFrame M i w f`: `loopAmb M w ∘ f` is the ambient derivative of the brane parametrization applied to a
  positively oriented basis (`graphBraneChordFibreOrientation`) at the point over `u w`;
* **`LoopBraneFrame.exists_pos`** (two brane frames at one point differ by a change of positive determinant),
  **`LoopBraneFrame.range_eq`**, `LoopBraneFrame.injective`;
* **`exists_continuous_loopBraneFrame`**: along any continuous path of side points there is a continuous family of brane
  frames (`exists_oriented_compact_stripBraneFrame` and the Gram left inverse `spatialGramLeftInverse`).
-/

public noncomputable section

open Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Excision

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (Dt → Vec3)
local notation "rk" => Fintype.card Dt
local notation "Iₛ" => sphereProductModel Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "labels" => FloerGeometry.sideLabels X
local notation "Br" i:max => graphBranes G φ (V2.decoration (FloerGeometry.sideLabels X i))

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-! ### The ambient reading of the polygon planes -/

/-- **The ambient fibre derivative of the reference tube at the zero section.** -/
@[expose] def loopAmb (w : ℂ) : Fibre →L[ℝ] Ambient :=
  fiberDerivative (graphPolygonTransportAmbient G φ labels (u.toFun 0)) (M.A.features w, 0)

theorem continuousOn_loopAmb : ContinuousOn (loopAmb M) d₀.val.surface :=
  (contDiff_graphPolygonAmbientVertical G φ labels (u.toFun 0)).continuous.comp_continuousOn
    (M.A.contDiffOn_features.continuousOn.prodMk continuousOn_const)

/-- `loopAmb` is the inclusion derivative after the rotation tangent. -/
theorem loopAmb_eq (w : ℂ) :
    loopAmb M w = (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion Dt)
        (TiltedTorus.productRotation (M.A.transport.rotation w) (u.toFun 0))).comp
      (graphPolygonRotationTangent (u.toFun 0) (M.A.transport.rotation w)).toContinuousLinearMap := by
  ext v d : 2
  have h1 := graphPolygonTransportAmbient_fiberDerivative_zero G φ labels (u.toFun 0)
    (M.A.parameters w) v d
  have h2 := sphereProductInclusion_mfderiv_apply (D := Dt)
    (TiltedTorus.productRotation (M.A.transport.rotation w) (u.toFun 0))
    (graphPolygonRotationTangent (u.toFun 0) (M.A.transport.rotation w) v) d
  change loopAmb M w v d = (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion Dt)
    (TiltedTorus.productRotation (M.A.transport.rotation w) (u.toFun 0)))
      (graphPolygonRotationTangent (u.toFun 0) (M.A.transport.rotation w) v) d
  rw [h2]
  apply WithLp.ofLp_injective
  exact h1

theorem loopAmb_apply (w : ℂ) (y : Fibre) :
    loopAmb M w y = mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion Dt)
      (TiltedTorus.productRotation (M.A.transport.rotation w) (u.toFun 0))
        (graphPolygonRotationTangent (u.toFun 0) (M.A.transport.rotation w) y) := by
  rw [loopAmb_eq]
  rfl

theorem loopAmb_injective (w : ℂ) : Injective (loopAmb M w) := by
  rw [loopAmb_eq]
  exact (injective_sphereProductInclusion_mfderiv _).comp
    (graphPolygonRotationTangent (u.toFun 0) (M.A.transport.rotation w)).injective

/-! ### Brane frames -/

/-- **A positively oriented brane frame** of the polygon planes of side `i` at `w`: read in the ambient space it is
the derivative of the brane parametrization, at the point over `u w`, applied to a positively oriented basis. -/
@[expose] def LoopBraneFrame (i : Fin (n + 1)) (w : ℂ) (f : (Fin rk → ℝ) →L[ℝ] Fibre) : Prop :=
  ∃ (p : (Br i).carrier) (β : Basis (Fin rk) ℝ (TangentSpace (Br i).model p)),
    (Br i).embedding p = u.toFun w ∧
    β.orientation = graphBraneChordFibreOrientation G φ (V2.decoration (labels i)) p ∧
    ∀ v, loopAmb M w (f v) =
      mfderiv (Br i).model 𝓘(ℝ, Ambient) (sphereProductInclusion Dt ∘ (Br i).embedding) p
        (β.equivFun.symm v)

theorem brane_injective (i : Fin (n + 1)) : Injective (Br i).embedding :=
  (JainFirst.Floer.V4.graphBranes_valid G φ _).2.1.isEmbedding.injective

/-- The ambient derivative of the brane parametrization is the inclusion derivative of the brane
derivative. -/
theorem mfderiv_brane_comp (i : Fin (n + 1)) (p : (Br i).carrier) (v : TangentSpace (Br i).model p) :
    mfderiv (Br i).model 𝓘(ℝ, Ambient) (sphereProductInclusion Dt ∘ (Br i).embedding) p v =
      mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion Dt) ((Br i).embedding p)
        (mfderiv (Br i).model Iₛ (Br i).embedding p v) := by
  have hB := JainFirst.Floer.V4.graphBranes_valid G φ (V2.decoration (labels i))
  let : IsManifold (Br i).model ∞ (Br i).carrier := hB.1
  have hj := (sphereProductInclusion_contMDiff Dt).mdifferentiableAt (x := (Br i).embedding p) (by simp)
  have he := hB.2.1.isImmersion.contMDiff.mdifferentiableAt (x := p) (by simp)
  rw [mfderiv_comp p hj he]
  rfl

/-- A brane vector at the point over a side point is read by `loopAmb` from a vector of the polygon planes. -/
theorem exists_loopAmb_eq_brane {i : Fin (n + 1)} {w : ℂ} (hw : w ∈ d₀.val.side i)
    (p : (Br i).carrier) (hp : (Br i).embedding p = u.toFun w) (v : TangentSpace (Br i).model p) :
    ∃ y ∈ polygonPlanes M i w, loopAmb M w y =
      mfderiv (Br i).model 𝓘(ℝ, Ambient) (sphereProductInclusion Dt ∘ (Br i).embedding) p v := by
  have hws : w ∈ d₀.val.surface := side_subset_surface' d₀.val i hw
  have hc : TiltedTorus.productRotation (M.A.transport.rotation w) (u.toFun 0) = (Br i).embedding p :=
    (M.A.transport.rotation_base_eq w hws).trans hp.symm
  let R := graphPolygonRotationTangent (u.toFun 0) (M.A.transport.rotation w)
  let a : Fibre := mfderiv (Br i).model Iₛ (Br i).embedding p v
  refine ⟨R.symm a, ?_, ?_⟩
  · change R.symm a ∈ GraphPolygonReferenceField.planes G φ labels M.A u.onSide i w
    rw [GraphPolygonReferenceField.planes_mem G φ labels M.A u.onSide hw]
    refine ⟨p, hp.trans ?_, ?_⟩
    · exact ((M.A.transport.rotation_base_eq w hws).symm)
    · exact ⟨a, LinearMap.mem_range_self _ v, (R.apply_symm_apply a).symm⟩
  · rw [loopAmb_apply, R.apply_symm_apply, mfderiv_brane_comp, hc]

theorem LoopBraneFrame.injective {i : Fin (n + 1)} {w : ℂ} {f : (Fin rk → ℝ) →L[ℝ] Fibre}
    (hf : LoopBraneFrame M i w f) : Injective f := by
  obtain ⟨p, β, -, -, hfv⟩ := hf
  have hB := JainFirst.Floer.V4.graphBranes_valid G φ (V2.decoration (labels i))
  let : IsManifold (Br i).model ∞ (Br i).carrier := hB.1
  intro v v' h
  have h' := congrArg (loopAmb M w) h
  rw [hfv, hfv, mfderiv_brane_comp, mfderiv_brane_comp] at h'
  exact β.equivFun.symm.injective (hB.2.1.isImmersion.mfderiv_injective (by simp) p
    (injective_sphereProductInclusion_mfderiv _ h'))

/-- **A brane frame spans the polygon planes.** -/
theorem LoopBraneFrame.range_eq {i : Fin (n + 1)} {w : ℂ} (hw : w ∈ d₀.val.side i)
    {f : (Fin rk → ℝ) →L[ℝ] Fibre} (hf : LoopBraneFrame M i w f) :
    LinearMap.range (f : (Fin rk → ℝ) →ₗ[ℝ] Fibre) = polygonPlanes M i w := by
  have hinj := hf.injective
  obtain ⟨p, β, hp, -, hfv⟩ := hf
  have hle : LinearMap.range (f : (Fin rk → ℝ) →ₗ[ℝ] Fibre) ≤ polygonPlanes M i w := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨y, hy, hyv⟩ := exists_loopAmb_eq_brane M hw p hp (β.equivFun.symm v)
    have : y = f v := loopAmb_injective M w (hyv.trans (hfv v).symm)
    exact this ▸ hy
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hpf : finrank ℝ (polygonPlanes M i w) = finrank ℝ (Br i).modelSpace :=
    GraphPolygonReferenceField.planes_finrank G φ labels M.A u.onSide hw
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun, hpf]
  exact ((Module.finrank_eq_card_basis β).trans (Fintype.card_fin _)).symm

/-- **Two brane frames at one point differ by a change of positive determinant.** -/
theorem LoopBraneFrame.exists_pos {i : Fin (n + 1)} {w : ℂ} {f f' : (Fin rk → ℝ) →L[ℝ] Fibre}
    (hf : LoopBraneFrame M i w f) (hf' : LoopBraneFrame M i w f') :
    ∃ P : (Fin rk → ℝ) →ₗ[ℝ] (Fin rk → ℝ),
      (f' : (Fin rk → ℝ) →ₗ[ℝ] Fibre) = (f : (Fin rk → ℝ) →ₗ[ℝ] Fibre) ∘ₗ P ∧ 0 < LinearMap.det P := by
  obtain ⟨p, β, hp, hβ, hfv⟩ := hf
  obtain ⟨p', β', hp', hβ', hfv'⟩ := hf'
  obtain rfl : p' = p := brane_injective i (hp'.trans hp.symm)
  refine ⟨(β'.equivFun.symm.trans β.equivFun).toLinearMap, ?_, ?_⟩
  · refine LinearMap.ext fun v ↦ loopAmb_injective M w ?_
    change loopAmb M w (f' v) = loopAmb M w (f (β.equivFun (β'.equivFun.symm v)))
    rw [hfv, hfv', LinearEquiv.symm_apply_apply]
  · have hmat : LinearMap.toMatrix' (β'.equivFun.symm.trans β.equivFun).toLinearMap = β.toMatrix β' := by
      ext k j
      rw [LinearMap.toMatrix'_apply, Basis.toMatrix_apply]
      change β.equivFun (β'.equivFun.symm (Pi.single j 1)) k = _
      have hs : β'.equivFun.symm (Pi.single j 1) = β' j := by
        rw [LinearEquiv.symm_apply_eq]
        funext k
        rw [Basis.equivFun_self]
        simp [Pi.single_apply, eq_comm]
      rw [hs]
      rfl
    rw [← LinearMap.det_toMatrix', hmat, ← Basis.det_apply]
    exact (Basis.orientation_eq_iff_det_pos β β').1 (hβ.trans hβ'.symm)

/-- **Continuous brane frames along a path of side points.** -/
theorem exists_continuous_loopBraneFrame [Nonempty Dt] {i : Fin (n + 1)} (c : C(ChordInterval, ℂ))
    (hc : ∀ t, c t ∈ d₀.val.side i) :
    ∃ F : ChordInterval → (Fin rk → ℝ) →L[ℝ] Fibre, Continuous F ∧ ∀ t, LoopBraneFrame M i (c t) (F t) := by
  have hB := JainFirst.Floer.V4.graphBranes_valid G φ (V2.decoration (labels i))
  let : IsManifold (Br i).model ∞ (Br i).carrier := hB.1
  let : IsManifold (Br i).model 1 (Br i).carrier := IsManifold.of_le (n := ∞) (by simp)
  let : Nonempty (Fin rk) := ⟨⟨0, Fintype.card_pos⟩⟩
  have hcS : ∀ t, c t ∈ d₀.val.surface := fun t ↦ side_subset_surface' d₀.val i (hc t)
  let w' : C(ChordInterval, Dt → UnitSphere) :=
    ⟨u.toFun ∘ c, u.smooth.continuousOn.comp_continuous c.continuous hcS⟩
  have hw' : ∀ t, w' t ∈ range (Br i).embedding := by
    intro t
    change u.toFun (c t) ∈ (Br i).support
    rw [graphBranes_support]
    exact u.onSide i (hc t)
  have hj : ContMDiff (Br i).model 𝓘(ℝ, Ambient) 1 (sphereProductInclusion Dt ∘ (Br i).embedding) :=
    ((sphereProductInclusion_contMDiff Dt).comp hB.2.1.isImmersion.contMDiff).of_le (by simp)
  obtain ⟨p, β, hp, hβ, hcont⟩ := exists_oriented_compact_stripBraneFrame
    (graphBraneChordOrientation G φ (V2.decoration (labels i))) (Br i).embedding hB.2.1.isEmbedding
    (sphereProductInclusion Dt) hj w' hw'
  let Hᵥ := roundGraphSpatialFibreHilbert (E := Eg)
  let Hᵣ := roundGraphSpatialAmbientHilbert (E := Eg)
  let AF : ChordInterval → (Fin rk → ℝ) →L[ℝ] Ambient := fun t ↦
    (mfderiv (Br i).model 𝓘(ℝ, Ambient) (sphereProductInclusion Dt ∘ (Br i).embedding) (p t)).comp
      (β t).equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨fun t ↦ (spatialGramLeftInverse Hᵥ Hᵣ (loopAmb M (c t))).comp (AF t), ?_, fun t ↦ ?_⟩
  · have hA : Continuous fun t ↦ loopAmb M (c t) :=
      (continuousOn_loopAmb M).comp_continuous c.continuous hcS
    have hG := (contDiffOn_spatialGramLeftInverse (n := 0) Hᵥ Hᵣ).continuousOn.comp_continuous hA
      (fun t ↦ loopAmb_injective M (c t))
    exact hG.clm_comp hcont
  · refine ⟨p t, β t, hp t, by unfold graphBraneChordFibreOrientation; exact hβ t, fun v ↦ ?_⟩
    obtain ⟨y, -, hy⟩ := exists_loopAmb_eq_brane M (hc t) (p t) (hp t) ((β t).equivFun.symm v)
    change loopAmb M (c t) (spatialGramLeftInverse Hᵥ Hᵣ (loopAmb M (c t)) (AF t v)) = _
    have hAF : AF t v = loopAmb M (c t) y := hy.symm
    rw [hAF, spatialGramLeftInverse_apply Hᵥ Hᵣ _ (loopAmb_injective M (c t)), hy]

end JainFirst.Unconditional.Polygon.Caps.Degree
