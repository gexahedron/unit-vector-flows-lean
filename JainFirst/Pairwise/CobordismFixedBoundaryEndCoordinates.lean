module

public import JainFirst.Pairwise.CobordismFixedBoundaryCarriers
public import JainFirst.Floer.ScaledStripData
public import JainFirst.Floer.V4.PairExistence.StripChordDecay
public import JainFirst.PaperFaithful.Pearl2.OrdinarySmoothStructurePath
public import JainFirst.StripEnergyClass
import all JainFirst.Floer.StripCore
import all JainFirst.StripEnergyClass
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# The time-dependent equation on the true closed Darboux strip end

The zero Hamiltonian produces a constant end including both times on the
trace lines. A single fixed chart reads the true time-dependent complex
structure and both true derivatives, including at the boundary. The
finite energy of the native strip is precisely the integrable symplectic
area density of that closed strip.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Point" => (ℝ × ℝ)
local notation "P" => 𝓘(ℝ, Point)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local notation "Width" => Icc (0 : ℝ) 1

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

/-- Read the actual time-dependent structure, not a frozen replacement, in
one fixed target chart. -/
def cobordismFixedBoundary_endComplex (A : StripData form)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (p : ℝ × V) : V →L[ℝ] V :=
  (A.complexStructure.freezeSmooth p.1).chartPushforward ψ.toOpenPartialHomeomorph p.2

/-- Time and target derivatives of the genuine coordinate structure are smooth jointly. -/
theorem contDiffOn_cobordismFixedBoundary_endComplex [I.Boundaryless]
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) :
    ContDiffOn ℝ ∞ (cobordismFixedBoundary_endComplex A ψ) (univ ×ˢ ψ.target) :=
  contDiffOn_chartPushforward_frozen_path A.complexStructure ψ

/-- In a fixed chart the actual time-dependent field is conjugated by the
actual chart differential. -/
theorem cobordismFixedBoundary_endComplex_derivative
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (t : ℝ) {y : M} (hy : y ∈ ψ.source)
    (v : TangentSpace I y) :
    cobordismFixedBoundary_endComplex A ψ (t, ψ y) (mfderiv I 𝓘(ℝ, V) ψ y v) =
      mfderiv I 𝓘(ℝ, V) ψ y (A.complexStructure.tangentEndomorphism (t, y) v) := by
  let L : TangentSpace I y →L[ℝ] V := mfderiv I 𝓘(ℝ, V) ψ y
  have h := (A.complexStructure.freeze t).mfderiv_comp_toEndomorphism ψ.toOpenPartialHomeomorph
    hy (ψ.mdifferentiableAt (by simp) hy) (ψ.symm.mdifferentiableAt (by simp) (ψ.map_source hy))
  have he := (DFunLike.congr_fun h v).symm
  change (A.complexStructure.freeze t).chartPushforward ψ.toOpenPartialHomeomorph (ψ y) (L v) =
    L ((A.complexStructure.freeze t) y v) at he
  rw [A.complexStructure.freeze_apply] at he
  change (A.complexStructure.freezeSmooth t).chartPushforward ψ.toOpenPartialHomeomorph (ψ y) (L v) =
    L (A.complexStructure.tangentEndomorphism (t, y) v)
  rw [← SmoothAlmostComplexStructure.toContMDiff_chartPushforward (n := ⊤)]
  change ((A.complexStructure.freeze t).toSmooth.toContMDiff ⊤).chartPushforward
    ψ.toOpenPartialHomeomorph (ψ y) (L v) = _
  rw [ContMDiffAlmostComplexStructure.toSmooth_toContMDiff]
  exact he

/-- All the Darboux coordinate structures are tame, at each actual time. -/
theorem cobordismFixedBoundary_endComplex_tame
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (σ : SymplecticForm V)
    (hψ : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σ (mfderiv I 𝓘(ℝ, V) ψ y v) (mfderiv I 𝓘(ℝ, V) ψ y w))
    (t : ℝ) {x : V} (hx : x ∈ ψ.target) (w : V) (hw : w ≠ 0) :
    0 < σ w (cobordismFixedBoundary_endComplex A ψ (t, x) w) := by
  let y := ψ.symm x
  let v : TangentSpace I y := mfderiv 𝓘(ℝ, V) I ψ.symm x w
  have hy : y ∈ ψ.source := ψ.map_target hx
  have hxy : ψ y = x := ψ.right_inv hx
  have hv : mfderiv I 𝓘(ℝ, V) ψ y v = w := ψ.mfderiv_apply_mfderiv_symm_apply (by simp) hx w
  have hv₀ : v ≠ 0 := fun h ↦ hw (hv.symm.trans (h ▸ map_zero _))
  let L : TangentSpace I y →L[ℝ] V := mfderiv I 𝓘(ℝ, V) ψ y
  let J := cobordismFixedBoundary_endComplex A ψ
  let Jv := A.complexStructure.tangentEndomorphism (t, y) v
  have hJ : J (t, ψ y) (L v) = L Jv := cobordismFixedBoundary_endComplex_derivative (A := A) ψ t hy v
  have hJ' : L Jv = J (t, x) w := hJ.symm.trans (congrArg₂ (fun q (b : V) ↦ J (t, q) b) hxy hv)
  calc
    0 < form.eval₂ y v Jv := A.tame t y v hv₀
    _ = σ (L v) (L Jv) := hψ y hy v Jv
    _ = σ w (J (t, x) w) := congrArg₂ (fun a b : V ↦ σ a b) hv hJ'

/-- The area density in the true within derivatives is the original finite
strip energy density almost everywhere, including after closing the sides. -/
theorem integrableOn_cobordismFixedBoundary_area_of_zeroHamiltonian
    (u : Strip A input output) (hZero : ∀ t y, A.hamiltonian (t, y) = 0) :
    IntegrableOn (stripSymplecticAreaDensity form (stripMap u.map)) closedStrip := by
  have ho : openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := Set.ext (fun z ↦ by simp [openStrip])
  have hc : closedStrip = (univ : Set ℝ) ×ˢ Width := Set.ext (fun z ↦ by simp [closedStrip])
  have hμ : (volume : Measure Point).restrict openStrip = volume.restrict closedStrip := by
    rw [ho, hc, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      restrict_Ioo_eq_restrict_Icc]
  rw [IntegrableOn, ← hμ]
  apply u.finiteEnergy.congr
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  filter_upwards [ae_restrict_mem hOpen.measurableSet] with z hz
  have hN : closedStrip ∈ 𝓝 z := mem_of_superset (hOpen.mem_nhds hz)
    (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hN' : (univ : Set ℝ) ×ˢ Width ∈ 𝓝 z := hc ▸ hN
  let D : Point →L[ℝ] TangentSpace I (stripMap u.map z) := mfderiv P I (stripMap u.map) z
  let DW : Point →L[ℝ] TangentSpace I (stripMap u.map z) :=
    mfderivWithin P I (stripMap u.map) ((univ : Set ℝ) ×ˢ Width) z
  have hD : DW = D := mfderivWithin_of_mem_nhds hN'
  calc
    stripDensity A u.map z = form.eval₂ (stripMap u.map z) (D ds) (D dt) := by
      rw [stripDensity, stripTimeDerivative, show (fun y ↦ A.hamiltonian (z.2, y)) = fun _ ↦ 0 from
        funext (hZero z.2), SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero]
      rfl
    _ = form.eval₂ (stripMap u.map z) (DW ds) (DW dt) := by rw [hD]
    _ = stripSymplecticAreaDensity form (stripMap u.map) z := form.eval₂_apply _ _ _

/-- Both true within derivatives in any chart on a closed longitudinal
window are obtained by applying the chart differential to the original
closed-strip derivatives. -/
theorem cobordismFixedBoundary_endCoordinateDerivative
    (u : Strip A input output) (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    {Q : Set Point} (hQ : UniqueDiffOn ℝ Q) (hsub : Q ⊆ closedStrip)
    (hmap : MapsTo (stripMap u.map) Q ψ.source) {z : Point} (hz : z ∈ Q) (w : Point) :
    fderivWithin ℝ (ψ ∘ stripMap u.map) Q z w =
      mfderiv I 𝓘(ℝ, V) ψ (stripMap u.map z) (mfderivWithin P I (stripMap u.map) closedStrip z w) := by
  have hdψ := ψ.mdifferentiableAt (by simp) (hmap hz)
  have hdu := u.smooth.mdifferentiableOn (by simp) z (hsub hz)
  have hD := (hdψ.hasMFDerivAt.comp_hasMFDerivWithinAt z
    (hdu.hasMFDerivWithinAt.mono hsub)).mfderivWithin (hQ.uniqueMDiffOn z hz)
  rw [mfderivWithin_eq_fderivWithin] at hD
  exact DFunLike.congr_fun hD w

/-- The actual closed-strip equation is preserved on a closed Darboux
window on either tail, even when the prescribed endpoint structures differ. -/
theorem cobordismFixedBoundary_endCoordinateEquation [I.Boundaryless]
    (u : Strip A input output) (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    {X : Set ℝ} (hX : IsClosed X) (hX' : UniqueDiffOn ℝ X)
    (hmap : MapsTo (stripMap u.map) (X ×ˢ Width) ψ.source) :
    let Q := X ×ˢ Width
    let v := ψ ∘ stripMap u.map
    let J := cobordismFixedBoundary_endComplex A ψ
    ContDiffOn ℝ ∞ v Q ∧ ∀ z ∈ Q,
      fderivWithin ℝ v Q z ds = -J (z.2, v z) (fderivWithin ℝ v Q z dt) := by
  let Q := X ×ˢ Width
  let v := ψ ∘ stripMap u.map
  let J := cobordismFixedBoundary_endComplex A ψ
  have hQ : UniqueDiffOn ℝ Q := hX'.prod uniqueDiffOn_Icc_zero_one
  have hsub : Q ⊆ closedStrip := fun _ hz ↦ hz.2
  have hv : ContDiffOn ℝ ∞ v Q :=
    contMDiffOn_iff_contDiffOn.1 (ψ.contMDiffOn.comp (u.smooth.mono hsub) hmap)
  refine ⟨hv, ?_⟩
  let D := fderivWithin ℝ v Q
  have hCD : ContinuousOn D Q := hv.continuousOn_fderivWithin hQ (by simp)
  have hJ : ContinuousOn (fun z : Point ↦ J (z.2, v z)) Q :=
    (contDiffOn_cobordismFixedBoundary_endComplex (A := A) ψ).continuousOn.comp
      (continuous_snd.continuousOn.prodMk hv.continuousOn) (fun _ hz ↦ ⟨mem_univ _, ψ.map_source (hmap hz)⟩)
  have ha : Q ⊆ closure (X ×ˢ Ioo (0 : ℝ) 1) := by
    rw [closure_prod_eq, hX.closure_eq, closure_Ioo zero_ne_one]
  refine Set.EqOn.of_subset_closure ?_ (hCD.clm_apply continuousOn_const)
    ((hJ.clm_apply (hCD.clm_apply continuousOn_const)).neg)
    (prod_mono le_rfl Ioo_subset_Icc_self) ha
  intro z hz
  have hzQ : z ∈ Q := ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
  have hzO : z ∈ openStrip := hz.2
  have hNear : closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hzO) (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hd (w : Point) : D z w = mfderiv I 𝓘(ℝ, V) ψ (stripMap u.map z)
      (mfderiv P I (stripMap u.map) z w) := by
    rw [← mfderivWithin_of_mem_nhds hNear]
    exact cobordismFixedBoundary_endCoordinateDerivative u ψ hQ hsub hmap hzQ w
  have hEq := u.equation z hzO
  rw [stripTimeDerivative, show (fun y ↦ A.hamiltonian (z.2, y)) = fun _ ↦ 0 from funext (hZero z.2),
    SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero] at hEq
  have hEq' := eq_neg_of_add_eq_zero_left hEq
  change D z ds = -J (z.2, v z) (D z dt)
  rw [hd ds, hd dt, show J (z.2, v z) = cobordismFixedBoundary_endComplex A ψ (z.2, ψ (stripMap u.map z))
    from rfl, cobordismFixedBoundary_endComplex_derivative ψ z.2 (hmap hzQ), hEq', map_neg]

end JainFirst.Pairwise
