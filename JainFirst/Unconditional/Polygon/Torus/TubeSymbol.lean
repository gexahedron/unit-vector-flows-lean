module

public import JainFirst.Unconditional.Polygon.Torus.AmbientEquation
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain

/-!
# The literal linearization symbol of a height-pair strip (gate2-torus2, package G2)

For a strip `u` of a height pair `pair₀ X Y` and a rotation transport `T`, the spatial chart uses the
literal finite-feature coefficients `roundGraphSpatialPrincipal` (`G`) and
`roundGraphSpatialZerothResidual` (`F`) at the background jet `roundGraphSpatialJetAt … T z`. By
`spatialLinearization_ae` the linearization acts on a weighted jet `j = (ξ, ∂ₛξ, ∂ₜξ)` through the
*symbol* `j₂ + G(b z, 0) j₃ + ∂_ξF(b z, 0) j₁` (`tubeSymbol`).

* `tubeSymbol_eq` (G2): the symbol is the Gram read `R(z)` of the ambient linearized Floer operator
  applied to `V j`, `V(z) = ∂_ξ(roundGraphSpatialAmbient G φ (HeightGraphStripMap.ofStrip G X Y u))(f z, 0)` the vertical derivative of the ambient tube:
  `R(z)(V j₂ + Jᵃ V j₃ + DJᵃ[V j₁](∂ₜu − X u) − Jᵃ X(V j₁) + ∂ₛV j₁ + Jᵃ ∂ₜV j₁)`.
* `tubeSymbol_frame`: for a field `σ` with `V σ = W` near `z`, the symbol of the jet of `σ` is
  `R(z)(𝓛 W)`, `𝓛 = ambientLinearization`.
* `tubeVertical_frame` / `tubeRead_inclusion`: for any spatial tube `S` with the literal compact tube,
  `V(w) ∘ S.frame 0 w` is the inclusion derivative and `R(w) ∘ dι = S.frame 0 w` on the tangent
  space of `u w`.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Unconditional.Polygon.Torus

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Point" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Ambient" => (D → Vec3)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "P" => (D → UnitSphere)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "L" X => V2.decoratedLabels G X
local notation "Jets" => RoundGraphSpatialJetFeatures E

variable {X Y : Option V2.Label}
  {input output : HamiltonianChord (roundGraphHeightPairData G φ X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  (u : Strip (roundGraphHeightPairData G φ X Y) input output)
  (T : StripProductTransport
    (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)))


/-- The vertical derivative of the ambient tube at the centre. -/
@[expose] def tubeVertical (w : Point) : Fibre →L[ℝ] Ambient :=
  fiberDerivative (roundGraphSpatialAmbient G φ (HeightGraphStripMap.ofStrip G X Y u)) ((roundGraphSpatialFeatureMap G φ (HeightGraphStripMap.ofStrip G X Y u) T) w, 0)

/-- The Gram read of the ambient tube at the centre. -/
@[expose] def tubeRead (w : Point) : Ambient →L[ℝ] Fibre :=
  roundGraphSpatialRead G φ (HeightGraphStripMap.ofStrip G X Y u) ((roundGraphSpatialFeatureMap G φ (HeightGraphStripMap.ofStrip G X Y u) T) w, 0)

/-- The literal symbol of the spatial linearization at `z` on a raw jet. -/
@[expose] def tubeSymbol (z : Point) (j : Fibre × Fibre × Fibre) : Fibre :=
  j.2.1 + roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y u) (roundGraphHeightPairData G φ X Y).complexStructure
      (roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y u) T z, 0) j.2.2 +
    fderiv ℝ (fun q ↦ roundGraphSpatialZerothResidual G φ (HeightGraphStripMap.ofStrip G X Y u) (roundGraphHeightPairData G φ X Y).complexStructure
      (roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y u) T z, q)) 0 j.1

theorem tube_zero (w : Point) : (roundGraphSpatialAmbient G φ (HeightGraphStripMap.ofStrip G X Y u)) ((roundGraphSpatialFeatureMap G φ (HeightGraphStripMap.ofStrip G X Y u) T) w, 0) = stripAmbient u.map w := by
  have h := congrFun (roundGraphSpatialAmbient_eq_compactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T
    (stripParameter w.1, chordParameter w.2)) 0
  rw [Function.comp_apply, roundGraphSpatialCompactTube_zero] at h
  exact h

theorem tube_center_mem (w : Point) :
    ((roundGraphSpatialFeatureMap G φ (HeightGraphStripMap.ofStrip G X Y u) T) w, (0 : Fibre)) ∈ roundGraphSpatialCoefficientDomain G φ (HeightGraphStripMap.ofStrip G X Y u) := by
  refine ⟨roundGraphSpatialFiberDerivative_center_injective G φ (HeightGraphStripMap.ofStrip G X Y u) T _, ?_⟩
  change (roundGraphSpatialAmbient G φ (HeightGraphStripMap.ofStrip G X Y u)) ((roundGraphSpatialFeatureMap G φ (HeightGraphStripMap.ofStrip G X Y u) T) w, 0) ∈ _
  rw [tube_zero]
  exact stripAmbient_mem _ _

theorem tubeRead_tubeVertical (w : Point) (x : Fibre) :
    tubeRead G φ u T w (tubeVertical G φ u T w x) = x :=
  roundGraphSpatialRead_apply G φ (HeightGraphStripMap.ofStrip G X Y u) _ (tube_center_mem G φ u T w) x

private theorem closedStrip_mem_nhds'' {z : Point} (hz : z ∈ openStrip) : closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)

theorem differentiableAt_featureMap {z : Point} (hz : z ∈ openStrip) :
    DifferentiableAt ℝ (roundGraphSpatialFeatureMap G φ (HeightGraphStripMap.ofStrip G X Y u) T) z :=
  (((contDiffOn_roundGraphSpatialFeatureMap G φ (HeightGraphStripMap.ofStrip G X Y u) T) z (Ioo_subset_Icc_self hz)).contDiffAt
    (closedStrip_mem_nhds'' hz)).differentiableAt (by simp)

theorem contDiffAt_featureMap {z : Point} (hz : z ∈ openStrip) : ContDiffAt ℝ ∞ (roundGraphSpatialFeatureMap G φ (HeightGraphStripMap.ofStrip G X Y u) T) z :=
  ((contDiffOn_roundGraphSpatialFeatureMap G φ (HeightGraphStripMap.ofStrip G X Y u) T) z (Ioo_subset_Icc_self hz)).contDiffAt
    (closedStrip_mem_nhds'' hz)

/-- **G2: the literal symbol.** -/
theorem tubeSymbol_eq {z : Point} (hz : z ∈ openStrip) (j : Fibre × Fibre × Fibre) :
    tubeSymbol G φ u T z j =
      tubeRead G φ u T z (tubeVertical G φ u T z j.2.1 +
        heightJ G φ X Y (stripAmbient u.map z) (tubeVertical G φ u T z j.2.2) +
        (fderiv ℝ (heightJ G φ X Y) (stripAmbient u.map z) (tubeVertical G φ u T z j.1)
            (fderiv ℝ (stripAmbient u.map) z (0, 1) - heightX G φ X Y (stripAmbient u.map z)) -
          heightJ G φ X Y (stripAmbient u.map z) (heightX G φ X Y (tubeVertical G φ u T z j.1)) +
          fderiv ℝ (tubeVertical G φ u T) z (1, 0) j.1 +
          heightJ G φ X Y (stripAmbient u.map z) (fderiv ℝ (tubeVertical G φ u T) z (0, 1) j.1))) := by
  set 𝒯 := roundGraphSpatialAmbient G φ (HeightGraphStripMap.ofStrip G X Y u) with h𝒯def
  set χ := roundGraphSpatialFeatureMap G φ (HeightGraphStripMap.ofStrip G X Y u) T with hχdef
  let Φ : Point × Fibre → Ambient := fun p ↦ 𝒯 (χ p.1, p.2)
  let AA : Point → Ambient → Ambient →L[ℝ] Ambient := fun _ ↦ heightJ G φ X Y
  let XX : Point → Ambient → Ambient := fun _ y ↦ heightX G φ X Y y
  let H : Point × Fibre → Ambient →L[ℝ] Fibre :=
    fun p ↦ roundGraphSpatialRead G φ (HeightGraphStripMap.ofStrip G X Y u) (χ p.1, p.2)
  have hχ : DifferentiableAt ℝ χ z := differentiableAt_featureMap G φ u T hz
  have h𝒯 : ContDiff ℝ ∞ 𝒯 := contDiff_roundGraphSpatialAmbient G φ _
  have hΦ : ContDiffAt ℝ 2 Φ (z, 0) := by
    have h1 : ContDiffAt ℝ ∞ (fun p : Point × Fibre ↦ (χ p.1, p.2)) (z, 0) :=
      ((contDiffAt_featureMap G φ u T hz).comp (z, 0) contDiffAt_fst).prodMk contDiffAt_snd
    exact ((h𝒯.contDiffAt.comp (z, 0) h1).of_le (by simp))
  have hchain (x : Fibre) (a : Point) :
      fderiv ℝ (fun w ↦ 𝒯 (χ w, x)) z a = fderiv ℝ 𝒯 (χ z, x) (fderiv ℝ χ z a, 0) := by
    have hp : HasFDerivAt (fun w ↦ (χ w, x)) ((fderiv ℝ χ z).prod 0) z :=
      hχ.hasFDerivAt.prodMk (hasFDerivAt_const x z)
    have hc := (h𝒯.differentiable (by simp) (χ z, x)).hasFDerivAt.comp z hp
    rw [show (fun w ↦ 𝒯 (χ w, x)) = 𝒯 ∘ (fun w ↦ (χ w, x)) from rfl, hc.fderiv]
    rfl
  have hJet : roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y u) T z =
      (χ z, (fderiv ℝ χ z (1, 0), fderiv ℝ χ z (0, 1))) := by
    unfold roundGraphSpatialJetAt
    dsimp only
    rw [fderivWithin_of_mem_nhds (closedStrip_mem_nhds'' hz)]
  have hF (x : Fibre) : roundGraphSpatialZerothResidual G φ (HeightGraphStripMap.ofStrip G X Y u)
      (roundGraphHeightPairData G φ X Y).complexStructure
        (roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y u) T z, x) =
      H (z, x) (spatialChartPerturbedCRResidual Φ AA XX (1, 0) (0, 1) z x) := by
    rw [hJet]
    unfold roundGraphSpatialZerothResidual roundGraphSpatialPrimary roundGraphSpatialHorizontal
      roundGraphSpatialComplex spatialChartPerturbedCRResidual chartBaseFDeriv
    simp only [AA, XX, H, Φ, hchain, heightJ_eq, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
    rfl
  have hu0 : (fun w ↦ Φ (w, 0)) = stripAmbient u.map := funext fun w ↦ tube_zero G φ u T w
  have hΦz : Φ (z, 0) = stripAmbient u.map z := tube_zero G φ u T z
  have hzero : spatialChartPerturbedCRResidual Φ AA XX (1, 0) (0, 1) z 0 = 0 := by
    have h := heightAmbientResidual_eq_zero G φ X Y u hz
    unfold ambientResidual at h
    unfold spatialChartPerturbedCRResidual chartBaseFDeriv
    rw [hu0, hΦz]
    exact h
  have hdom := tube_center_mem G φ u T z
  have hdomOpen := isOpen_roundGraphSpatialCoefficientDomain G φ (HeightGraphStripMap.ofStrip G X Y u)
  have hH : DifferentiableAt ℝ (fun x ↦ H (z, x)) 0 := by
    have hR := ((contDiffOn_roundGraphSpatialRead G φ (HeightGraphStripMap.ofStrip G X Y u)) _
      hdom).contDiffAt (hdomOpen.mem_nhds hdom)
    exact (hR.differentiableAt (by simp)).comp (0 : Fibre)
      ((hasFDerivAt_const (χ z) (0 : Fibre)).prodMk (hasFDerivAt_id 0)).differentiableAt
  have hA : DifferentiableAt ℝ (AA z) (Φ (z, 0)) := by
    rw [hΦz]
    exact differentiableAt_heightJ G φ X Y (stripAmbient_mem _ _)
  have hX : DifferentiableAt ℝ (XX z) (Φ (z, 0)) := (heightX G φ X Y).differentiableAt
  have hD := fderiv_spatialChartPerturbedCRResidual_in_frame hΦ hA hX hH (1, 0) (0, 1) hzero j.1
  have hFfun : (fun q ↦ roundGraphSpatialZerothResidual G φ (HeightGraphStripMap.ofStrip G X Y u)
      (roundGraphHeightPairData G φ X Y).complexStructure
        (roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y u) T z, q)) =
      fun y ↦ H (z, y) (spatialChartPerturbedCRResidual Φ AA XX (1, 0) (0, 1) z y) := funext hF
  have hV : ∀ w, chartFibreFDeriv Φ w 0 = tubeVertical G φ u T w := by
    intro w
    unfold chartFibreFDeriv tubeVertical
    exact (hasFDerivAt_fiberDerivative 𝒯 (p := (χ w, (0 : Fibre)))
      (h𝒯.differentiable (by simp) _)).fderiv
  have hVfun : (fun w ↦ chartFibreFDeriv Φ w 0) = tubeVertical G φ u T := funext hV
  have hBase : chartBaseFDeriv Φ z 0 = fderiv ℝ (stripAmbient u.map) z := by
    unfold chartBaseFDeriv
    rw [hu0]
  have hPrincipal : roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y u)
      (roundGraphHeightPairData G φ X Y).complexStructure
        (roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y u) T z, 0) j.2.2 =
      tubeRead G φ u T z (heightJ G φ X Y (stripAmbient u.map z) (tubeVertical G φ u T z j.2.2)) := by
    rw [hJet]
    unfold roundGraphSpatialPrincipal roundGraphSpatialPrimary roundGraphSpatialComplex
    dsimp only
    rw [heightJ_eq]
    change tubeRead G φ u T z (heightJ G φ X Y (𝒯 (χ z, 0)) (tubeVertical G φ u T z j.2.2)) = _
    have h0 : 𝒯 (χ z, 0) = stripAmbient u.map z := tube_zero G φ u T z
    rw [h0]
  unfold tubeSymbol
  rw [hFfun, hD, hPrincipal, hVfun, hBase, hV z, hΦz]
  conv_lhs => rw [← tubeRead_tubeVertical G φ u T z j.2.1]
  simp only [AA, XX, H, (heightX G φ X Y).fderiv, map_add]
  rfl

/-- **The symbol of a frame field.** If `V σ = W` near `z`, the symbol of the jet of `σ` at `z` is
the read of the ambient linearization in the direction `W`. -/
theorem tubeSymbol_frame {z : Point} (hz : z ∈ openStrip) {σ : Point → Fibre} {W : Point → Ambient}
    (hσ : DifferentiableAt ℝ σ z)
    (hW : W =ᶠ[𝓝 z] fun w ↦ tubeVertical G φ u T w (σ w)) :
    tubeSymbol G φ u T z (σ z, fderiv ℝ σ z (1, 0), fderiv ℝ σ z (0, 1)) =
      tubeRead G φ u T z (ambientLinearization (heightJ G φ X Y) (heightX G φ X Y)
        (stripAmbient u.map) W z) := by
  have hVd : DifferentiableAt ℝ (tubeVertical G φ u T) z := by
    have h1 : ContDiffAt ℝ ∞ (fun w ↦ ((roundGraphSpatialFeatureMap G φ (HeightGraphStripMap.ofStrip G X Y u) T) w, (0 : Fibre))) z :=
      (contDiffAt_featureMap G φ u T hz).prodMk contDiffAt_const
    have h2 : ContDiff ℝ ∞ (fiberDerivative (roundGraphSpatialAmbient G φ (HeightGraphStripMap.ofStrip G X Y u))) := contDiff_roundGraphSpatialVertical G φ (HeightGraphStripMap.ofStrip G X Y u)
    exact ((h2.contDiffAt.comp z h1).differentiableAt (by simp))
  have hWd : HasFDerivAt (fun w ↦ tubeVertical G φ u T w (σ w))
      ((tubeVertical G φ u T z).comp (fderiv ℝ σ z) +
        (fderiv ℝ (tubeVertical G φ u T) z).flip (σ z)) z :=
    hVd.hasFDerivAt.clm_apply hσ.hasFDerivAt
  have hWz : W z = tubeVertical G φ u T z (σ z) := hW.self_of_nhds
  rw [tubeSymbol_eq G φ u T hz]
  unfold ambientLinearization
  rw [hW.fderiv_eq, hWd.fderiv, hWz]
  congr 1
  simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, map_add]
  abel

/-! ### The spatial tube frame -/

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}

/-- The vertical derivative of the ambient tube composed with the native frame at the centre is the
inclusion derivative. -/
theorem tubeVertical_frame (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T) {w : Point}
    (hw : w ∈ closedStrip) (x : TangentSpace Iₛ (stripMap (S.map 0) w)) :
    tubeVertical G φ u T w (S.frame 0 w x) =
      mfderiv Iₛ Iₐ (sphereProductInclusion D) (stripMap (S.map 0) w) x := by
  classical
  have hb := S.zero_mem_region
  have h0 : S.value 0 ⟨w, hw⟩ = 0 := by rw [map_zero]; rfl
  have hball : (0 : Fibre) ∈ Metric.ball 0 S.radius := Metric.mem_ball_self S.radius_pos
  have hFr : (S.frame 0 w : Fibre ≃L[ℝ] Fibre) = S.tube_frame w 0 hball := by
    rw [S.frame_eq_tubeFrame hb hw]
    let fr (q : Fibre) : Fibre ≃L[ℝ] Fibre :=
      if h : q ∈ Metric.ball 0 S.radius then S.tube_frame w q h else ContinuousLinearEquiv.refl ℝ _
    have hfr (q : Fibre) (hq : q ∈ Metric.ball 0 S.radius) : fr q = S.tube_frame w q hq := by
      simp only [fr, dite_eq_left hq]
    rw [← hfr _ (S.value_ball hb _), h0, hfr 0 hball]
  let q : ChordInterval × ChordInterval := (stripParameter w.1, chordParameter w.2)
  let tb : Fibre → P := fun b ↦ S.tube (w, b)
  have hg : tb = fun b ↦ roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T
      (q, b) := by
    funext b
    change S.tube (w, b) = _
    rw [← S.compactTube_pullback, hTube]
  have hpt : stripMap (S.map 0) w = S.tube (w, 0) := by
    rw [S.stripMap_eq_tube hb hw, h0]
  have hgd : MDifferentiableAt 𝓘(ℝ, Fibre) Iₛ tb 0 := by
    rw [hg]
    exact (contMDiff_roundGraphSpatialCompactTube_fiber G φ (HeightGraphStripMap.ofStrip G X Y u)
      T q).mdifferentiableAt (by simp)
  have hid : MDifferentiableAt Iₛ Iₐ (sphereProductInclusion D) (tb 0) :=
    (sphereProductInclusion_contMDiff D).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (0 : Fibre) hid hgd
  have hig : sphereProductInclusion D ∘ tb = fun b ↦
      roundGraphSpatialAmbient G φ (HeightGraphStripMap.ofStrip G X Y u)
        (roundGraphSpatialFeatureMap G φ (HeightGraphStripMap.ofStrip G X Y u) T w, b) := by
    rw [hg]
    exact (roundGraphSpatialAmbient_eq_compactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T q).symm
  rw [hig, mfderiv_eq_fderiv] at hcomp
  have hvert : fderiv ℝ (fun b ↦ roundGraphSpatialAmbient G φ (HeightGraphStripMap.ofStrip G X Y u)
      (roundGraphSpatialFeatureMap G φ (HeightGraphStripMap.ofStrip G X Y u) T w, b)) 0 =
      tubeVertical G φ u T w :=
    (hasFDerivAt_fiberDerivative (roundGraphSpatialAmbient G φ (HeightGraphStripMap.ofStrip G X Y u))
      (p := (roundGraphSpatialFeatureMap G φ (HeightGraphStripMap.ofStrip G X Y u) T w, (0 : Fibre)))
      ((contDiff_roundGraphSpatialAmbient G φ
        (HeightGraphStripMap.ofStrip G X Y u)).differentiable (by simp) _)).fderiv
  rw [hvert] at hcomp
  have hgen : ∀ y : Fibre, tubeVertical G φ u T w y =
      mfderiv Iₛ Iₐ (sphereProductInclusion D) (S.tube (w, 0)) ((S.tube_frame w 0 hball).symm y) := by
    intro y
    rw [S.tube_frame_symm w 0 hball y]
    exact DFunLike.congr_fun hcomp y
  have hsym : ((S.tube_frame w 0 hball).symm (S.frame 0 w x) : Fibre) = (x : Fibre) := by
    rw [← hFr]
    exact ContinuousLinearEquiv.symm_apply_apply _ _
  have key : ∀ (p p' : P) (_ : p = p') (y : Fibre),
      mfderiv Iₛ Iₐ (sphereProductInclusion D) p y = mfderiv Iₛ Iₐ (sphereProductInclusion D) p' y := by
    intro p p' h y
    subst h
    rfl
  rw [hgen, hsym]
  exact key _ _ hpt.symm x

/-- The Gram read of the inclusion derivative is the native frame at the centre. -/
theorem tubeRead_inclusion (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T) {w : Point}
    (hw : w ∈ closedStrip) (x : TangentSpace Iₛ (stripMap (S.map 0) w)) :
    tubeRead G φ u T w (mfderiv Iₛ Iₐ (sphereProductInclusion D) (stripMap (S.map 0) w) x) =
      S.frame 0 w x := by
  rw [← tubeVertical_frame G φ u T S hTube hw x, tubeRead_tubeVertical]

/-- On inclusion tangents the vertical derivative inverts the read. -/
theorem tubeVertical_tubeRead_inclusion (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T) {w : Point}
    (hw : w ∈ closedStrip) (x : TangentSpace Iₛ (stripMap (S.map 0) w)) :
    tubeVertical G φ u T w
        (tubeRead G φ u T w (mfderiv Iₛ Iₐ (sphereProductInclusion D) (stripMap (S.map 0) w) x)) =
      mfderiv Iₛ Iₐ (sphereProductInclusion D) (stripMap (S.map 0) w) x := by
  rw [tubeRead_inclusion G φ u T S hTube hw x, tubeVertical_frame G φ u T S hTube hw x]

end JainFirst.Unconditional.Polygon.Torus
