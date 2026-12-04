module

public import JainFirst.Pairwise.NativeCylindricalDiagonalActual
import all JainFirst.Floer.StripCore
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Literal constant-fibre maps in the edge-first ambient manifold

Projection discards only the planar coordinate and insertion restores the
chosen constant planar point. Their actual manifold derivatives identify the
native strip equation for data that split on that fibre. For the literal
product symplectic forms, their actual energy densities are equal. No strip
equivalence or equality of equations or energy is supplied as a hypothesis.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped Topology Manifold ContDiff

namespace JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre

open Floer GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N]

local notation "M" => CobordismFixedBoundaryAmbient N
local notation "IM" => ModelWithCorners.prod Iₜ I
local notation "C" => (Pair × N)
local notation "IC" => ModelWithCorners.prod Iₚ I

/-- The literal compact-factor projection in the original edge-first coordinates. -/
def compactProjection (x : M) : C := (x.1.2, x.2)

/-- Insertion into one actual planar fibre, retaining every compact factor. -/
def compactInsertion (c : ℂ) (p : C) : M := ((c, p.1), p.2)

theorem contMDiff_compactProjection : ContMDiff IM IC ∞ (compactProjection (N := N)) :=
  (contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd

theorem contMDiff_compactInsertion (c : ℂ) : ContMDiff IC IM ∞ (compactInsertion (N := N) c) :=
  (contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd

theorem compactProjection_derivative (x : M) (v : TangentSpace IM x) :
    mfderiv IM IC compactProjection x v = (v.1.2, v.2) := by
  change mfderiv IM IC (fun x : M ↦ (x.1.2, x.2)) x v = _
  erw [mfderiv_prodMk (mdifferentiableAt_snd.comp x mdifferentiableAt_fst)
    mdifferentiableAt_snd]
  change (mfderiv IM Iₚ (Prod.snd ∘ Prod.fst) x v,
    mfderiv IM I Prod.snd x v) = _
  rw [mfderiv_comp_apply x mdifferentiableAt_snd mdifferentiableAt_fst,
    mfderiv_fst, mfderiv_snd, mfderiv_snd]
  rfl

theorem compactInsertion_derivative (c : ℂ) (p : C) (v : TangentSpace IC p) :
    mfderiv IC IM (compactInsertion c) p v = ((0, v.1), v.2) := by
  change mfderiv IC IM (fun p : C ↦ ((c, p.1), p.2)) p v = _
  rw [mfderiv_prodMk (mdifferentiableAt_const.prodMk mdifferentiableAt_fst)
    mdifferentiableAt_snd]
  change (mfderiv IC Iₜ (fun p : C ↦ (c, p.1)) p v,
    mfderiv IC I Prod.snd p v) = _
  rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_fst,
    mfderiv_const, mfderiv_fst, mfderiv_snd]
  rfl

def projectMap (f : C(Square, M)) : C(Square, C) :=
  (⟨compactProjection, (continuous_snd.comp continuous_fst).prodMk continuous_snd⟩ : C(M, C)).comp f

def insertMap (c : ℂ) (f : C(Square, C)) : C(Square, M) :=
  (⟨compactInsertion c, (continuous_const.prodMk continuous_fst).prodMk continuous_snd⟩ : C(C, M)).comp f

@[simp] theorem projectMap_insertMap (c : ℂ) (f : C(Square, C)) :
    projectMap (insertMap c f) = f := by
  ext p : 1
  rfl

theorem insertMap_projectMap (c : ℂ) (f : C(Square, M))
    (hc : ∀ p, (f p).1.1 = c) : insertMap c (projectMap f) = f := by
  ext p : 1
  exact Prod.ext (Prod.ext (hc p).symm rfl) rfl

theorem projectMap_smooth {f : C(Square, M)}
    (hf : ContMDiffOn IP IM ∞ (stripMap f) closedStrip) :
    ContMDiffOn IP IC ∞ (stripMap (projectMap f)) closedStrip :=
  contMDiff_compactProjection.comp_contMDiffOn hf

theorem insertMap_smooth (c : ℂ) {f : C(Square, C)}
    (hf : ContMDiffOn IP IC ∞ (stripMap f) closedStrip) :
    ContMDiffOn IP IM ∞ (stripMap (insertMap c f)) closedStrip :=
  (contMDiff_compactInsertion c).comp_contMDiffOn hf

private theorem strip_differentiable {E' H' M' : Type}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    {f : C(Square, M')}
    (hf : ContMDiffOn IP I' ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    MDifferentiableAt IP I' (stripMap f) z :=
  ((hf.mono (fun _ h ↦ Ioo_subset_Icc_self h)).mdifferentiableOn
    (by simp)).mdifferentiableAt ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)

theorem projectMap_derivative {f : C(Square, M)}
    (hf : ContMDiffOn IP IM ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) (v : ℝ × ℝ) :
    mfderiv IP IC (stripMap (projectMap f)) z v =
      ((mfderiv IP IM (stripMap f) z v).1.2,
        (mfderiv IP IM (stripMap f) z v).2) := by
  exact (mfderiv_comp_apply z ((contMDiff_compactProjection (I := I)).mdifferentiableAt (by simp))
    (strip_differentiable hf hz) v).trans (compactProjection_derivative _ _)

theorem insertMap_derivative (c : ℂ) {f : C(Square, C)}
    (hf : ContMDiffOn IP IC ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) (v : ℝ × ℝ) :
    mfderiv IP IM (stripMap (insertMap c f)) z v =
      ((0, (mfderiv IP IC (stripMap f) z v).1),
        (mfderiv IP IC (stripMap f) z v).2) := by
  exact (mfderiv_comp_apply z ((contMDiff_compactInsertion (I := I) c).mdifferentiableAt (by simp))
    (strip_differentiable hf hz) v).trans (compactInsertion_derivative _ _ _)

variable [IsManifold I ∞ N]

/-- The actual edge-first cylindrical product form, including all remaining factors. -/
abbrev ambientForm (formN : SmoothTwoForm I N) : SmoothTwoForm IM M :=
  nativeLiftedCollarForm.prod formN

/-- The corresponding actual compact end form. -/
abbrev compactForm (formN : SmoothTwoForm I N) : SmoothTwoForm IC C :=
  (sphereAreaForm.prod sphereAreaForm).prod formN

variable {formN : SmoothTwoForm I N} (A : StripData (ambientForm formN))
  (B : StripData (compactForm formN))
  (hA : ∀ t x, A.hamiltonian (t, x) = 0)
  (hB : ∀ t x, B.hamiltonian (t, x) = 0)

include hA hB in
theorem insertMap_timeDerivative (c : ℂ) {f : C(Square, C)}
    (hf : ContMDiffOn IP IC ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripTimeDerivative A (insertMap c f) z =
      ((0, (stripTimeDerivative B f z).1), (stripTimeDerivative B f z).2) := by
  simp only [stripTimeDerivative, insertMap_derivative c hf hz,
    funext (hA z.2), funext (hB z.2), SmoothTwoForm.hamiltonianVectorField_const,
    Pi.zero_apply, sub_zero]

include hA hB in
/-- Equality of the genuine geometric density follows from the actual
product forms and vanishing planar derivative. -/
theorem insertMap_density (c : ℂ) {f : C(Square, C)}
    (hf : ContMDiffOn IP IC ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripDensity A (insertMap c f) z = stripDensity B f z := by
  simp only [stripDensity, insertMap_derivative c hf hz,
    insertMap_timeDerivative A B hA hB c hf hz, ambientForm, compactForm,
    nativeLiftedCollarForm, SmoothTwoForm.eval₂_prod,
    Manifold.tangentSpaceProdEquiv_apply, SmoothBundleForm.eval₂_zero_left, zero_add]
  rfl

variable (c : ℂ)
  (hJ : ∀ (t : ℝ) (p : Pair × N) (v : TangentSpace (ModelWithCorners.prod Iₚ I) p),
    A.complexStructure.tangentEndomorphism (t, compactInsertion c p) ((0, v.1), v.2) =
      ((0, (B.complexStructure.tangentEndomorphism (t, p) v).1),
        (B.complexStructure.tangentEndomorphism (t, p) v).2))

include hA hB hJ in
/-- The actual native residual on the end fibre is the insertion of the
compact-factor residual, obtained from the geometric splitting of `J`. -/
theorem insertMap_residual {f : C(Square, C)}
    (hf : ContMDiffOn IP IC ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    mfderiv IP IM (stripMap (insertMap c f)) z (1, 0) +
      A.complexStructure.tangentEndomorphism (z.2, stripMap (insertMap c f) z)
        (stripTimeDerivative A (insertMap c f) z) =
      let r := mfderiv IP IC (stripMap f) z (1, 0) +
        B.complexStructure.tangentEndomorphism (z.2, stripMap f z)
          (stripTimeDerivative B f z)
      ((0, r.1), r.2) := by
  rw [insertMap_derivative c hf hz, insertMap_timeDerivative A B hA hB c hf hz]
  erw [hJ]
  let v := mfderiv IP IC (stripMap f) z (1, 0)
  let w := B.complexStructure.tangentEndomorphism (z.2, stripMap f z)
    (stripTimeDerivative B f z)
  change (((0 : ℂ) + 0, v.1 + w.1), v.2 + w.2) = ((0, v.1 + w.1), v.2 + w.2)
  rw [zero_add]

include hA hB hJ in
/-- The equations are equivalent pointwise on the actual constant-fibre
map; this is a derived equality, not a Floer-equation premise. -/
theorem insertMap_equation_iff {f : C(Square, C)}
    (hf : ContMDiffOn IP IC ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    (mfderiv IP IM (stripMap (insertMap c f)) z (1, 0) +
      A.complexStructure.tangentEndomorphism (z.2, stripMap (insertMap c f) z)
        (stripTimeDerivative A (insertMap c f) z) = 0) ↔
      (mfderiv IP IC (stripMap f) z (1, 0) +
        B.complexStructure.tangentEndomorphism (z.2, stripMap f z)
          (stripTimeDerivative B f z) = 0) := by
  rw [insertMap_residual A B hA hB c hJ hf hz]
  constructor
  · intro h
    apply Prod.ext
    · exact congrArg (fun v : TangentSpace IM (compactInsertion c (stripMap f z)) ↦ v.1.2) h
    · exact congrArg (fun v : TangentSpace IM (compactInsertion c (stripMap f z)) ↦ v.2) h
  · intro h
    rw [h]
    rfl

end JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre
