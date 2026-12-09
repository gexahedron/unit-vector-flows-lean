module

public import JainFirst.Unconditional.Polygon.Torus.AmbientStructure
public import JainFirst.Analysis.SpatialChartHamiltonianDifferential
public import JainFirst.Floer.Strip
import all JainFirst.Analysis.SpatialChartMixedDifferential
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization

/-!
# The ambient Floer equation of a height-pair strip (gate2-torus2, package G1)

For a map `w : ℝ × ℝ → A` into a normed space, an operator field `J : A → End(A)` and a linear
vector field `Xa`, the *ambient residual* is `∂ₛw + J(w)(∂ₜw − Xa w)` (`ambientResidual`), and
its *ambient linearization* along `u` in a direction field `W` is
`DJ(u)[W](∂ₜu − Xa u) − J(u)(Xa W) + ∂ₛW + J(u)∂ₜW` (`ambientLinearization`).

* `ambientLinearization_eq_zero_of_family`: the linearization vanishes in the derivative direction of
  every `C²` family of solutions (an application of the project's chart differentiation lemma
  `fderiv_spatialChartPerturbedCRResidual_in_frame`).
* `heightAmbientResidual_eq_zero` (G1): every strip of a height pair `pair₀ X Y`, read in the ambient
  space `Dart E → ℝ³` through the sphere inclusion, solves the ambient equation for the ambient
  extension of `J₀` (`heightJ`) and the ambient height field (`heightX`) at every point of the open
  strip.
* `heightJ_residual_component`: the `d`-th component of `J(y)(Q − Xa y)` only sees `y d` and `Q d`
  (block form of `J₀` and of the height field).
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Polygon.Torus

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)

/-! ### Generic ambient residual and its linearization -/

section Generic

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The ambient Floer residual `∂ₛw + J(w)(∂ₜw − Xa w)` at a point. -/
@[expose] def ambientResidual (J : A → A →L[ℝ] A) (Xa : A →L[ℝ] A) (w : Point → A) (z : Point) :
    A :=
  fderiv ℝ w z (1, 0) + J (w z) (fderiv ℝ w z (0, 1) - Xa (w z))

/-- The ambient linearization of the residual along `u` in the direction field `W`. -/
@[expose] def ambientLinearization (J : A → A →L[ℝ] A) (Xa : A →L[ℝ] A) (u W : Point → A)
    (z : Point) : A :=
  fderiv ℝ J (u z) (W z) (fderiv ℝ u z (0, 1) - Xa (u z)) - J (u z) (Xa (W z)) +
    fderiv ℝ W z (1, 0) + J (u z) (fderiv ℝ W z (0, 1))

theorem ambientLinearization_congr {J : A → A →L[ℝ] A} {Xa : A →L[ℝ] A} {u u' W W' : Point → A}
    {z : Point} (hu : u =ᶠ[𝓝 z] u') (hW : W =ᶠ[𝓝 z] W') :
    ambientLinearization J Xa u W z = ambientLinearization J Xa u' W' z := by
  unfold ambientLinearization
  rw [hu.eq_of_nhds, hW.eq_of_nhds, hu.fderiv_eq, hW.fderiv_eq]

/-- **Linearization along a family of solutions.** If every member of a `C²` family `w(·, r)` solves
the ambient equation at `z` (for `r` near `0`), the linearization along `w(·, 0)` vanishes at `z` in
the derivative direction `∂ᵣw(·, 0)`. -/
theorem ambientLinearization_eq_zero_of_family [FiniteDimensional ℝ A]
    {J : A → A →L[ℝ] A} {Xa : A →L[ℝ] A}
    {w : Point × ℝ → A} {z : Point} (hw : ContDiffAt ℝ 2 w (z, 0))
    (hJ : DifferentiableAt ℝ J (w (z, 0)))
    (hres : ∀ᶠ r in 𝓝 (0 : ℝ), ambientResidual J Xa (fun q ↦ w (q, r)) z = 0) :
    ambientLinearization J Xa (fun q ↦ w (q, 0)) (fun q ↦ fderiv ℝ (fun r ↦ w (q, r)) 0 1) z
      = 0 := by
  let AA : Point → A → A →L[ℝ] A := fun _ ↦ J
  let XX : Point → A → A := fun _ y ↦ Xa y
  have hres' : ∀ y : ℝ, spatialChartPerturbedCRResidual w AA XX (1, 0) (0, 1) z y =
      ambientResidual J Xa (fun q ↦ w (q, y)) z := fun _ ↦ rfl
  have hzero : spatialChartPerturbedCRResidual w AA XX (1, 0) (0, 1) z 0 = 0 := by
    rw [hres']
    exact hres.self_of_nhds
  have hL := hasFDerivAt_chartFibreFDeriv_base hw
  have hWd : HasFDerivAt (fun q ↦ chartFibreFDeriv w q 0 1)
      ((fderiv ℝ (fun q ↦ chartFibreFDeriv w q 0) z).flip 1) z := by
    have h := hL.clm_apply (hasFDerivAt_const (1 : ℝ) z)
    rw [hL.fderiv]
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using h
  by_contra hne
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr hne)
  have hX : DifferentiableAt ℝ (XX z) (w (z, 0)) := Xa.differentiableAt
  have h := fderiv_spatialChartPerturbedCRResidual_in_frame (H := fun _ ↦ ℓ) hw hJ hX
    (differentiableAt_const ℓ) (1, 0) (0, 1) hzero (1 : ℝ)
  have hconst : (fun y : ℝ ↦ (fun _ : Point × ℝ ↦ ℓ) (z, y)
      (spatialChartPerturbedCRResidual w AA XX (1, 0) (0, 1) z y)) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hres] with y hy
    rw [hres', hy, map_zero]
  rw [hconst.fderiv_eq, fderiv_const_apply, zero_apply] at h
  apply (norm_ne_zero_iff.mpr hne)
  have hℓ' : ℓ (ambientLinearization J Xa (fun q ↦ w (q, 0))
      (fun q ↦ fderiv ℝ (fun r ↦ w (q, r)) 0 1) z) = 0 := by
    refine Eq.trans ?_ h.symm
    change ℓ _ = ℓ _
    congr 1
    unfold ambientLinearization
    rw [show (fun q ↦ fderiv ℝ (fun r ↦ w (q, r)) 0 1) = fun q ↦ chartFibreFDeriv w q 0 1 from rfl,
      hWd.fderiv]
    simp only [AA, XX, ContinuousLinearMap.flip_apply, Xa.fderiv, chartBaseFDeriv, chartFibreFDeriv]
  rw [hℓ'] at hℓ
  exact_mod_cast hℓ.symm

end Generic

/-! ### The height pair -/

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Ambient" => (D → Vec3)
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "P" => (D → UnitSphere)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "L" X => V2.decoratedLabels G X

/-- The ambient extension of `J₀` for a height pair (independent of time). -/
@[expose] def heightJ (X Y : Option V2.Label) (y : Ambient) : Ambient →L[ℝ] Ambient :=
  roundSpatialAmbientStructure D (pair₀ X Y).complexStructure (0, y)

/-- The ambient height vector field of a height pair. -/
@[expose] def heightX (X Y : Option V2.Label) : Ambient →L[ℝ] Ambient :=
  spatialAmbientHeightField D (roundGraphHeightAxes G φ X Y)

theorem heightJ_eq (X Y : Option V2.Label) (t : ℝ) (y : Ambient) :
    roundSpatialAmbientStructure D (pair₀ X Y).complexStructure (t, y) = heightJ G φ X Y y :=
  roundSpatialAmbientStructure_height_time G φ X Y t 0 y

theorem contDiffOn_heightJ (X Y : Option V2.Label) :
    ContDiffOn ℝ ∞ (heightJ G φ X Y) (sphereProductAmbientOpen D : Set Ambient) :=
  (contDiffOn_roundSpatialAmbientStructure D (pair₀ X Y).complexStructure).comp
    ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun _ hy ↦ ⟨mem_univ _, hy⟩)

theorem differentiableAt_heightJ (X Y : Option V2.Label) {y : Ambient}
    (hy : y ∈ sphereProductAmbientOpen D) : DifferentiableAt ℝ (heightJ G φ X Y) y :=
  ((contDiffOn_heightJ G φ X Y y hy).contDiffAt
    ((sphereProductAmbientOpen D).isOpen.mem_nhds hy)).differentiableAt (by simp)

theorem heightX_apply (X Y : Option V2.Label) (y : Ambient) (d : D) :
    heightX G φ X Y y d = spatialAmbientHeightField D (roundGraphHeightAxes G φ X Y) y d := rfl

/-- The height field acts dart by dart. -/
theorem heightX_component (X Y : Option V2.Label) {y y' : Ambient} (d : D) (h : y d = y' d) :
    heightX G φ X Y y d = heightX G φ X Y y' d := by
  unfold heightX spatialAmbientHeightField
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, h]

open scoped Classical in
/-- **Block form of the residual term.** The `d`-th component of `J(y)(Q − Xa y)` only depends on
`y d` and `Q d`. -/
theorem heightJ_residual_component (X Y : Option V2.Label) {y y' : Ambient}
    (hy : y ∈ sphereProductAmbientOpen D) (hy' : y' ∈ sphereProductAmbientOpen D) (d : D)
    (hyd : y d = y' d) (Q Q' : Ambient) (hQ : Q d = Q' d) :
    heightJ G φ X Y y (Q - heightX G φ X Y y) d = heightJ G φ X Y y' (Q' - heightX G φ X Y y') d := by
  unfold heightJ
  rw [roundSpatialAmbientStructure_height_component G φ X Y 0 hy hy' d hyd,
    roundSpatialAmbientStructure_height_component G φ X Y 0 hy' hy' d rfl (Q' - _)]
  simp only [Pi.sub_apply, hQ, heightX_component G φ X Y d hyd]

open scoped Classical in
/-- A field supported on one dart is mapped to a field supported on that dart. -/
theorem heightJ_single (X Y : Option V2.Label) {y : Ambient} (hy : y ∈ sphereProductAmbientOpen D)
    (d : D) (w : Vec3) :
    heightJ G φ X Y y (Pi.single d w) = Pi.single d (heightJ G φ X Y y (Pi.single d w) d) := by
  funext e
  by_cases he : e = d
  · subst he
    simp
  · rw [Pi.single_eq_of_ne he]
    unfold heightJ
    rw [roundSpatialAmbientStructure_height_component G φ X Y 0 hy hy e rfl,
      Pi.single_eq_of_ne he, Pi.single_zero, map_zero, Pi.zero_apply]

omit [Fintype E] in
theorem mem_sphereProductAmbientOpen [Fintype D] {y : Ambient} :
    y ∈ sphereProductAmbientOpen D ↔ ∀ d, y d ≠ 0 :=
  Iff.rfl

/-- The ambient reading of a strip map. -/
@[expose] def stripAmbient (map : C(ChordInterval × ChordInterval, P)) (z : Point) : Ambient :=
  sphereProductInclusion D (stripMap map z)

theorem stripAmbient_mem (map : C(ChordInterval × ChordInterval, P)) (z : Point) :
    stripAmbient map z ∈ sphereProductAmbientOpen D :=
  sphereProductInclusion_mem_ambientOpen D _

private theorem closedStrip_mem_nhds' {z : Point} (hz : z ∈ openStrip) : closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)

/-- The ambient derivative of a smooth strip map is the inclusion derivative of its manifold
derivative. -/
theorem fderiv_stripAmbient {map : C(ChordInterval × ChordInterval, P)}
    (hsmooth : ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap map) closedStrip) {z : Point}
    (hz : z ∈ openStrip) (a : Point) :
    fderiv ℝ (stripAmbient map) z a =
      mfderiv Iₛ Iₐ (sphereProductInclusion D) (stripMap map z)
        (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap map) z a) := by
  have hum : MDifferentiableAt 𝓘(ℝ, Point) Iₛ (stripMap map) z :=
    ((hsmooth z (Ioo_subset_Icc_self hz)).contMDiffAt (closedStrip_mem_nhds' hz)).mdifferentiableAt
      (by simp)
  have hi : MDifferentiableAt Iₛ Iₐ (sphereProductInclusion D) (stripMap map z) :=
    (sphereProductInclusion_contMDiff D).mdifferentiableAt (by simp)
  have h := mfderiv_comp z hi hum
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h a

/-- **G1: the ambient Floer equation.** A strip of the height pair `pair₀ X Y`, read in the ambient
space, solves `∂ₛu + Jᵃ(u)(∂ₜu − X_H u) = 0` at every point of the open strip. -/
theorem heightAmbientResidual_eq_zero (X Y : Option V2.Label)
    {input output : HamiltonianChord (pair₀ X Y) (L X) (L Y)}
    (u : Strip (pair₀ X Y) input output) {z : Point} (hz : z ∈ openStrip) :
    ambientResidual (heightJ G φ X Y) (heightX G φ X Y) (stripAmbient u.map) z = 0 := by
  have hVF : (sphereProductForm D).hamiltonianVectorField
      (fun q ↦ (pair₀ X Y).hamiltonian (z.2, q)) (stripMap u.map z) =
      (sphereProductForm D).hamiltonianVectorField
        (sphereProductHeight (roundGraphHeightAxes G φ X Y)) (stripMap u.map z) :=
    congrFun (congrFun (roundGraphHeightPairData_vectorField G φ X Y) z.2) (stripMap u.map z)
  have hX : heightX G φ X Y (stripAmbient u.map z) =
      mfderiv Iₛ Iₐ (sphereProductInclusion D) (stripMap u.map z)
        ((sphereProductForm D).hamiltonianVectorField
          (fun q ↦ (pair₀ X Y).hamiltonian (z.2, q)) (stripMap u.map z)) := by
    rw [hVF]
    exact spatialAmbientHeightField_eq D _ (stripMap u.map z)
  have hJ (v : TangentSpace Iₛ (stripMap u.map z)) :
      heightJ G φ X Y (stripAmbient u.map z)
          (mfderiv Iₛ Iₐ (sphereProductInclusion D) (stripMap u.map z) v) =
        mfderiv Iₛ Iₐ (sphereProductInclusion D) (stripMap u.map z)
          ((pair₀ X Y).complexStructure.tangentEndomorphism (z.2, stripMap u.map z) v) := by
    rw [← heightJ_eq G φ X Y z.2]
    exact roundSpatialAmbientStructure_apply_inclusion D _ z.2 (stripMap u.map z) v
  have heq := u.equation z hz
  unfold stripTimeDerivative at heq
  unfold ambientResidual
  rw [fderiv_stripAmbient u.smooth hz, fderiv_stripAmbient u.smooth hz, hX]
  have h2 := congrArg (mfderiv Iₛ Iₐ (sphereProductInclusion D) (stripMap u.map z)) heq
  rw [ContinuousLinearMap.map_add, ← hJ, ContinuousLinearMap.map_sub,
    ContinuousLinearMap.map_zero] at h2
  exact h2

end JainFirst.Unconditional.Polygon.Torus
