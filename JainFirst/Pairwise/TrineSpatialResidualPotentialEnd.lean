module

public import JainFirst.Pairwise.TrineSpatialSectionEndLimits
public import JainFirst.Analysis.SpatialChartHamiltonianDifferential
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# The actual limiting potential is the chord Hessian in the original frame

At a constant chord the ambient centre and its vertical differential are
constant in transverse time. Differentiating the geometric residual there
therefore retains the linear Hamiltonian term but no spurious derivative of
the displaced chart. The ambient derivative is applied only to physical
tangent directions coming from the actual tube.
-/

public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 TrineReindex JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 160000

local notation "Fibre" => TrineArcFibre
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Features" => TrineSpatialFeatures
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Rot" => (Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
local notation "Uₐ" => (sphereProductAmbientOpen (Fin 3) : Set Ambient)
local notation "side" out => (ite (out = true) chordStart chordFinish)

/-- A literal constant native chord is a zero of the time-dependent
Hamiltonian vector field at every interior chord time. -/
theorem trineSpatial_chordVectorField_zero_of_constant
    {D : StripData trineProductForm} (c : HamiltonianChord D globalTrine globalEquators)
    {a : TrineProduct} (ha : ∀ t, c.val t = a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    chordVectorField D t a = 0 := by
  have he : c.val ∘ chordParameter = fun _ : ℝ ↦ a := funext fun r ↦ ha (chordParameter r)
  have hc := c.property.2.2.2 t ht
  change mfderiv 𝓘(ℝ) _ (c.val ∘ chordParameter) t (1 : ℝ) =
    chordVectorField D t (c.val (chordParameter t)) at hc
  rw [ha (chordParameter t), he, mfderiv_const, zero_apply] at hc
  exact hc.symm

variable (f : C(Square, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))
  (D : StripData trineProductForm)

/-- On a literal constant end, the original finite residual's limiting vertical
derivative is precisely the Hamiltonian derivative in the original frame,
with its correct negative complex-structure factor. -/
theorem trineSpatialResidualPotential_at_constantEnd (out : Bool) (a : TrineProduct) (m : Rot)
    (ha : ∀ t, f (side out, t) = a) (hm : ∀ t, T.matrixMap (side out, t) = m)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (hX : chordVectorField D t a = 0) (v : Fibre) :
    let b := trineSpatialResidualLimitJet f T out t
    let z := b.1
    let y := trineSpatialInclusion a
    (trineSpatialResidualLinearCoefficients f D b).2 v =
      -(trineSpatialResidualRead f (z, 0)
        (trineSpatialAmbientComplex D (t, y)
          (fderiv ℝ (fun y ↦ trineSpatialAmbientHamiltonian D (t, y)) y
            (fiberDerivative (trineSpatialResidualAmbient f) (z, 0) v)))) := by
  let Φ := trineSpatialResidualAmbient f
  let H := trineSpatialResidualRead f
  let J (z : Features) (y : Ambient) := trineSpatialAmbientComplex D (z.1, y)
  let X (z : Features) (y : Ambient) := trineSpatialAmbientHamiltonian D (z.1, y)
  let raw : Fin 3 → Fin 3 → ℝ := fun i ↦ ofLp (toPi a i : Vec3)
  let p (s : ℝ) : Features := (s, raw, m)
  let dt : Features := (1, 0, 0)
  let q (s : ℝ) := (side out, chordParameter s)
  let z := p t
  let y := trineSpatialInclusion a
  have hPath : HasDerivAt p dt t := by
    exact (hasDerivAt_id t).prodMk (hasDerivAt_const t (raw, m))
  have hP (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : trineSpatialFeatures f T (q s) = p s := by
    change ((chordParameter s : ℝ),
      (fun i ↦ ofLp (trineSpatialIndexedMap f (q s) i : Vec3)), T.matrixMap (q s)) = _
    rw [trineSpatialIndexedMap_apply, show f (q s) = a from ha (chordParameter s),
      show T.matrixMap (q s) = m from hm (chordParameter s)]
    exact Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs))) rfl
  have hY (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : Φ (p s, 0) = y := by
    rw [← hP s hs]
    exact (trineSpatialResidualAmbient_eq_compactTube f T (q s) 0).trans
      (congrArg trineSpatialInclusion ((trineSpatialCompactTube_zero f T (q s)).trans (ha (chordParameter s))))
  have hVert (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (w : Fibre) (i : Fin 3) :
      ofLp (fiberDerivative Φ (p s, 0) w i) = trineSpatialDirection f m (trineSpatialFibreEquiv w) i := by
    rw [← hP s hs, trineSpatialResidualVertical_eq_indexed, map_zero, trineSpatialFiberDerivative_zero,
      ← trineSpatialDirection_eq_native, show T.matrixMap (q s) = m from hm (chordParameter s)]
  have hConstV (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      fiberDerivative Φ (p s, 0) = fiberDerivative Φ (z, 0) := by
    apply ContinuousLinearMap.ext
    intro w
    funext i
    apply ofLp_injective (p := 2)
    exact (hVert s hs w i).trans (hVert t ht w i).symm
  have hΦ := contDiff_trineSpatialResidualAmbient f
  have hD (x : Features × Fibre) : DifferentiableAt ℝ Φ x := hΦ.differentiable (by simp) x
  have hF (z : Features) (x : Fibre) :
      chartFibreFDeriv Φ z x = fiberDerivative Φ (z, x) := chartFibreFDeriv_eq_comp_inr (hD _)
  have hIns : DifferentiableAt ℝ (fun a : Features ↦ (a, (0 : Fibre))) z :=
    differentiableAt_id.prodMk (differentiableAt_const (0 : Fibre))
  have hB : chartBaseFDeriv Φ z 0 dt = 0 := by
    let G (z : Features) := Φ (z, 0)
    have hG : DifferentiableAt ℝ G z := by
      exact DifferentiableAt.comp (f := fun a : Features ↦ (a, (0 : Fibre))) (g := Φ) z
        (hD (z, 0)) hIns
    have hd := hG.hasFDerivAt.comp_hasDerivAt t hPath
    have hc : G ∘ p =ᶠ[𝓝 t] fun _ ↦ y := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hY s hs
    change fderiv ℝ G z dt = 0
    exact hd.deriv.symm.trans (hc.deriv_eq.trans (by simp))
  have hB' : fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w 0) z dt = 0 := by
    let G (z : Features) := chartFibreFDeriv Φ z 0
    have hG : DifferentiableAt ℝ G z := by
      have he : G = fun z ↦ fiberDerivative Φ (z, 0) := funext fun z ↦ hF z 0
      rw [he]
      exact ((contDiff_trineSpatialResidualVertical f).differentiable (by simp) (z, 0)).comp z hIns
    have hd := hG.hasFDerivAt.comp_hasDerivAt t hPath
    have hc : G ∘ p =ᶠ[𝓝 t] fun _ ↦ G z := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      change chartFibreFDeriv Φ (p s) 0 = chartFibreFDeriv Φ z 0
      rw [hF, hF]
      exact hConstV s hs
    exact hd.deriv.symm.trans (hc.deriv_eq.trans (by simp))
  have hX₀ : X z (Φ (z, 0)) = 0 := by
    rw [show Φ (z, 0) = y from hY t ht]
    change trineSpatialAmbientHamiltonian D (t, trineSpatialInclusion a) = 0
    rw [trineSpatialAmbientHamiltonian_inclusion, hX, map_zero]
  have hR₀ : spatialChartPerturbedCRResidual Φ J X 0 dt z 0 = 0 := by
    simp only [spatialChartPerturbedCRResidual, hB, hX₀, sub_zero, map_zero, add_zero]
  have hU : (t, Φ (z, 0)) ∈ (univ : Set ℝ) ×ˢ Uₐ :=
    ⟨mem_univ _, hY t ht ▸ trineSpatialInclusion_mem_ambientOpen a⟩
  have hUN := (isOpen_univ.prod (sphereProductAmbientOpen (Fin 3)).isOpen).mem_nhds hU
  have hPair : DifferentiableAt ℝ (fun a : Ambient ↦ (t, a)) (Φ (z, 0)) :=
    (differentiableAt_const t).prodMk differentiableAt_id
  have hJd : DifferentiableAt ℝ (J z) (Φ (z, 0)) :=
    (((contDiffOn_trineSpatialAmbientComplex D).contDiffAt hUN).differentiableAt
      (by simp)).comp _ hPair
  have hXd : DifferentiableAt ℝ (X z) (Φ (z, 0)) :=
    (((contDiffOn_trineSpatialAmbientHamiltonian D).contDiffAt hUN).differentiableAt
      (by simp)).comp _ hPair
  obtain ⟨U, r, _, hr, hRange, hdom⟩ := exists_trineSpatialResidualDomain f T
  have hzr : z ∈ range (trineSpatialFeatures f T) := ⟨q t, hP t ht⟩
  have hZdom : (z, 0) ∈ trineSpatialResidualDomain f :=
    hdom ⟨hRange hzr, mem_ball_self hr⟩
  have hHd : DifferentiableAt ℝ (fun x ↦ H (z, x)) (0 : Fibre) :=
    (((contDiffOn_trineSpatialResidualRead f).contDiffAt
      ((isOpen_trineSpatialResidualDomain f).mem_nhds hZdom)).differentiableAt
      (by simp)).comp _ ((differentiableAt_const z).prodMk differentiableAt_id)
  let b := trineSpatialResidualLimitJet f T out t
  have hb₁ : b.1 = z := hP t ht
  have hb₂ : b.2.1 = 0 := rfl
  have hb₃ : b.2.2 = dt := rfl
  have hEq : (fun x : Fibre ↦ trineSpatialResidualZeroth f D (b, x)) =
      fun x ↦ H (z, x) (spatialChartPerturbedCRResidual Φ J X 0 dt z x) := by
    funext x
    simp only [trineSpatialResidualZeroth, trineSpatialResidualPrimary, hb₁, hb₂, hb₃]
    unfold spatialChartPerturbedCRResidual
    rw [chartBaseFDeriv_eq_comp_inl (hD (z, x))]
    rfl
  have hDer := fderiv_spatialChartPerturbedCRResidual_in_frame
    (Φ := Φ) (A := J) (X := X) (H := H) (z := z) (x := 0)
    (hΦ.contDiffAt.of_le (by simp)) hJd hXd hHd 0 dt hR₀ v
  have hzY : Φ (z, 0) = y := hY t ht
  change fderiv ℝ (fun x : Fibre ↦ trineSpatialResidualZeroth f D (b, x)) 0 v =
    -(H (b.1, 0) (J z y (fderiv ℝ (X z) y (fiberDerivative Φ (b.1, 0) v))))
  rw [hEq, hDer, hb₁, hB, hB', hX₀, hF, hzY]
  simp

end JainFirst.Pairwise.TrineAmbient
