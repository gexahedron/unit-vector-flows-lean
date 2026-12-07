module

public import JainFirst.Pairwise.NativeContinuationEndpointCaps
public import JainFirst.Pairwise.NativeContinuationEndpointCapsShear
import all JainFirst.StripCapsChart
import all JainFirst.StripCapsRadial

/-!
# Smooth caps for the added-band endpoint paths

The lower half of a sewn path is the actual graph band and the upper half
is the original full path. The cap below smooths their joining parameter
explicitly. It retains all compact coordinates of the raw cap and uses the
same transverse reparametrization on its centre and attaching sides.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- The two separately flattened halves of the sewn transverse interval. -/
def endpointSewnParameter (t : ℝ) : ℝ :=
  (Real.smoothTransition (2 * t) + Real.smoothTransition (2 * t - 1)) / 2

theorem contDiff_endpointSewnParameter : ContDiff ℝ ∞ endpointSewnParameter := by
  have h₀ : ContDiff ℝ ∞ (fun t : ℝ ↦ 2 * t) := contDiff_const.mul contDiff_id
  have h₁ : ContDiff ℝ ∞ (fun t : ℝ ↦ 2 * t - 1) := h₀.sub contDiff_const
  exact ((Real.smoothTransition.contDiff.comp h₀).add
    (Real.smoothTransition.contDiff.comp h₁)).div_const 2

theorem endpointSewnParameter_mem_Icc (t : ℝ) :
    endpointSewnParameter t ∈ Icc (0 : ℝ) 1 := by
  constructor <;> dsimp only [endpointSewnParameter] <;>
    linarith [Real.smoothTransition.nonneg (2 * t),
      Real.smoothTransition.nonneg (2 * t - 1),
      Real.smoothTransition.le_one (2 * t), Real.smoothTransition.le_one (2 * t - 1)]

@[simp] theorem endpointSewnParameter_zero : endpointSewnParameter 0 = 0 := by
  simp [endpointSewnParameter, Real.smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]

@[simp] theorem endpointSewnParameter_one : endpointSewnParameter 1 = 1 := by
  norm_num [endpointSewnParameter, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))
local notation "Point" => ℝ × ℝ

/-- The full sewn path: added lower graph band, then the original path.
The graph-band interpretation of the first branch is proved below from
the original lower-label membership. -/
def endpointSewnPath (e : ℝ) (v : ℝ → M) (t : ℝ) : M :=
  if t ≤ 1 / 2 then endpointShearedPath W e (v 0) (2 * t)
  else v (2 * t - 1)

/-- A smooth formula for adjoining the constant-end-clock band to a raw
cap. The raw cap's constant lower transverse extension supplies the band. -/
def endpointSewnCap (e : ℝ) (cap : Point → M) (z : Point) : M :=
  endpointShearedPath W e (cap (z.1, 2 * z.2 - 1)) (Real.smoothTransition (2 * z.2))

omit [Fintype ι] in
/-- Every sphere coordinate is retained at the explicit raw transverse
parameter. The added band uses the raw cap's constant lower extension. -/
theorem endpointSewnCap_compact (e : ℝ) (cap : Point → M) (z : Point) :
    ((endpointSewnCap W e cap z).1.2, (endpointSewnCap W e cap z).2) =
      ((cap (z.1, 2 * z.2 - 1)).1.2, (cap (z.1, 2 * z.2 - 1)).2) := rfl

/-- Smoothness follows from a single global formula, without a smoothness
assertion for a merely continuous piecewise seam. -/
theorem contMDiff_endpointSewnCap (e : ℝ) {cap : Point → M}
    (hcap : ContMDiff 𝓘(ℝ, Point) I ∞ cap) :
    ContMDiff 𝓘(ℝ, Point) I ∞ (endpointSewnCap W e cap) := by
  have ht : ContDiff ℝ ∞ (fun z : Point ↦ 2 * z.2) := contDiff_const.mul contDiff_snd
  have hs : ContDiff ℝ ∞ (fun z : Point ↦ (z.1, 2 * z.2 - 1)) :=
    contDiff_fst.prodMk (ht.sub contDiff_const)
  have he : ContDiff ℝ ∞
      (fun z : Point ↦ -((1 - Real.smoothTransition (2 * z.2)) * e)) :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp ht)).mul contDiff_const).neg
  exact (contMDiff_planarGaugeMotion W).comp
    (he.contMDiff.prodMk (hcap.comp hs.contMDiff))

omit [Fintype ι] in
/-- The explicit flattened parameter reads the lower band and original
upper path at exactly the two parameters in the smooth cap formula. -/
theorem endpointSewnPath_parameter (e : ℝ) (v : ℝ → M) (t : ℝ) :
    endpointSewnPath W e v (endpointSewnParameter t) =
      endpointShearedPath W e (v (Real.smoothTransition (2 * t - 1)))
        (Real.smoothTransition (2 * t)) := by
  by_cases ht : t ≤ 1 / 2
  · have hz : Real.smoothTransition (2 * t - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have hp : endpointSewnParameter t ≤ 1 / 2 := by
      dsimp only [endpointSewnParameter]
      rw [hz]
      linarith [Real.smoothTransition.le_one (2 * t)]
    have he : 2 * endpointSewnParameter t = Real.smoothTransition (2 * t) := by
      dsimp only [endpointSewnParameter]
      rw [hz]
      ring
    rw [endpointSewnPath, ite_eq_left hp, he, hz]
  · have ho : Real.smoothTransition (2 * t) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have hpos : 0 < Real.smoothTransition (2 * t - 1) :=
      Real.smoothTransition.pos_of_pos (by linarith)
    have hp : ¬ endpointSewnParameter t ≤ 1 / 2 := by
      dsimp only [endpointSewnParameter]
      rw [ho]
      linarith
    have he : 2 * endpointSewnParameter t - 1 =
        Real.smoothTransition (2 * t - 1) := by
      dsimp only [endpointSewnParameter]
      rw [ho]
      ring
    rw [endpointSewnPath, ite_eq_right hp, he, ho]
    simp [endpointShearedPath]

omit [Fintype ι] in
/-- On the original moving graph, the tapered shear is literally the
added graph band, including all compact factors. -/
theorem endpointShearedPath_eq_graphBand (e t : ℝ) (x : M)
    (hx : x.1.1 ∈ range (cobordismFixedPlanarParam
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile e))) :
    endpointShearedPath W e x t =
      ((cobordismFixedPlanarParam
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (t * e))
        x.1.1.re, x.1.2), x.2) := by
  obtain ⟨a, ha⟩ := hx
  have hre : a = x.1.1.re := congrArg Complex.re ha
  have him : x.1.1.im =
      PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile e x.1.1.re := by
    have h := congrArg Complex.im ha
    change PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile e a = _ at h
    rw [hre] at h
    exact h.symm
  apply Prod.ext
  · apply Prod.ext
    · apply Complex.ext
      · rfl
      · change x.1.1.im + (-((1 - t) * e)) *
          (W.incomingProfile x.1.1.re - W.outgoingProfile x.1.1.re) =
            PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (t * e) x.1.1.re
        rw [him]
        dsimp only [PlanarGraphContinuation.height]
        ring
    · rfl
  · rfl

omit [Fintype ι] in
/-- This lower branch is the full added-band path of the original lower
point, with the original profile interpolation and compact coordinates. -/
theorem endpointSewnPath_lower_eq_graphBand (e : ℝ) (v : ℝ → M) {t : ℝ}
    (ht : t ≤ 1 / 2)
    (hv : (v 0).1.1 ∈ range (cobordismFixedPlanarParam
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile e))) :
    endpointSewnPath W e v t =
      ((cobordismFixedPlanarParam
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (2 * t * e))
        (v 0).1.1.re, (v 0).1.2), (v 0).2) := by
  rw [endpointSewnPath, ite_eq_left ht]
  exact endpointShearedPath_eq_graphBand W e (2 * t) (v 0) hv

/-- Literal radial chart caps are constant throughout their lower
transverse extension. This is a property of the map, with no decay premise. -/
theorem stripChartCap_lower_transverse_plateau
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞)
    (v : Point → M) (a r t : ℝ) (ht : t ≤ 0) :
    stripChartCap ψ v a (r, t) = stripChartCap ψ v a (r, 0) := by
  simp only [stripChartCap, stripCapRadial, stripCapReparam,
    Real.smoothTransition.zero_of_nonpos ht, Real.smoothTransition.zero]

omit [Fintype ι] in
/-- The literal attaching side is the sewn full slice at the same explicit
flattening used at the centre side. -/
theorem endpointSewnCap_attaching (e : ℝ) {cap : Point → M} {v : ℝ → M}
    (hcap : ∀ t, cap (1, t) = v (Real.smoothTransition t)) (t : ℝ) :
    endpointSewnCap W e cap (1, t) = endpointSewnPath W e v (endpointSewnParameter t) := by
  rw [endpointSewnPath_parameter]
  simp only [endpointSewnCap, hcap]

omit [Fintype ι] in
/-- The centre side retains the complete original end path inside the
sewn path; constant original ends may be read through their exact maps. -/
theorem endpointSewnCap_centre (e : ℝ) {cap : Point → M} {x : M} {v : ℝ → M}
    (hcap : ∀ t, cap (0, t) = x) (hv : ∀ t, v t = x) (t : ℝ) :
    endpointSewnCap W e cap (0, t) = endpointSewnPath W e v (endpointSewnParameter t) := by
  rw [endpointSewnPath_parameter]
  simp only [endpointSewnCap, hcap, hv]

omit [Fintype ι] in
@[simp] theorem endpointSewnCap_upper (e : ℝ) (cap : Point → M) (r : ℝ) :
    endpointSewnCap W e cap (r, 1) = cap (r, 1) := by
  norm_num [endpointSewnCap, endpointShearedPath,
    Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]

omit [Fintype ι] in
/-- The added-band side lies in the same fixed outgoing lower label. -/
theorem endpointSewnCap_lower_mem (e : ℝ) {cap : Point → M}
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (hflat : ∀ r t, t ≤ 0 → cap (r, t) = cap (r, 0))
    (hcap : ∀ r, cap (r, 0) ∈ cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile e) L)
    (r : ℝ) :
    endpointSewnCap W e cap (r, 0) ∈ cobordismFixedBoundaryLower W.outgoingProfile L := by
  have he : endpointSewnCap W e cap (r, 0) = endpointShearedPath W e (cap (r, 0)) 0 := by
    simp only [endpointSewnCap, mul_zero, zero_sub, Real.smoothTransition.zero]
    rw [hflat r (-1) (by norm_num)]
  rw [he, endpointShearedPath_eq_graphBand W e 0 (cap (r, 0)) (hcap r).1]
  change cobordismFixedPlanarParam
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (0 * e))
      (cap (r, 0)).1.1.re ∈ range (cobordismFixedPlanarParam W.outgoingProfile) ∧
    ((cap (r, 0)).1.2, (cap (r, 0)).2) ∈ L
  constructor
  · refine ⟨(cap (r, 0)).1.1.re, ?_⟩
    have hheight : PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (0 * e) =
        W.outgoingProfile := by
      funext x
      simp only [PlanarGraphContinuation.height, zero_mul, add_zero]
    rw [hheight]
  · exact (hcap r).2

/-- The full geometric cap contract for the literal sewn paths, with the
same explicit reparametrization on both vertical sides. -/
structure SewnEndpointCapAtPaths (cap : Point → M) (endPath slice : ℝ → M)
    (L₀ L₁ : Set M) : Prop where
  smooth : ContMDiff 𝓘(ℝ, Point) I ∞ cap
  centre : ∀ t, cap (0, t) = endPath (endpointSewnParameter t)
  attaching : ∀ t, cap (1, t) = slice (endpointSewnParameter t)
  lower : ∀ r, cap (r, 0) ∈ L₀
  upper : ∀ r, cap (r, 1) ∈ L₁

/-- An original labelled radial cap constructs the smooth sewn cap.
The lower plateau is discharged automatically for literal chart caps below. -/
theorem sewnEndpointCapAtPaths_of_radial (e : ℝ) {cap : Point → M} {x : M}
    {endPath slice : ℝ → M}
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere))) (U : Set M)
    (hcap : RadialEndpointCapAt («I» := I) cap x slice
      (cobordismFixedBoundaryLower
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile e) L) U)
    (hflat : ∀ r t, t ≤ 0 → cap (r, t) = cap (r, 0))
    (hend : ∀ t, endPath t = x) :
    SewnEndpointCapAtPaths (endpointSewnCap W e cap)
      (endpointSewnPath W e endPath) (endpointSewnPath W e slice)
      (cobordismFixedBoundaryLower W.outgoingProfile L) U := by
  refine ⟨contMDiff_endpointSewnCap W e hcap.smooth,
    endpointSewnCap_centre W e hcap.centre hend,
    endpointSewnCap_attaching W e hcap.attaching,
    endpointSewnCap_lower_mem W e L hflat hcap.lower, ?_⟩
  intro r
  rw [endpointSewnCap_upper]
  exact hcap.upper r

/-- The literal original chart cap supplies the needed plateau itself.
No further cap construction, convergence or seam hypothesis is introduced. -/
theorem sewnEndpointCapAtPaths_stripChartCap
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : ℝ) (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞)
    (v : Point → M) (a : ℝ) {x : M} {endPath : ℝ → M}
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere))) (U : Set M)
    (hcap : RadialEndpointCapAt («I» := I) (stripChartCap ψ v a) x (fun t ↦ v (a, t))
      (cobordismFixedBoundaryLower
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile e) L) U)
    (hend : ∀ t, endPath t = x) :
    SewnEndpointCapAtPaths (endpointSewnCap W e (stripChartCap ψ v a))
      (endpointSewnPath W e endPath) (endpointSewnPath W e (fun t ↦ v (a, t)))
      (cobordismFixedBoundaryLower W.outgoingProfile L) U :=
  sewnEndpointCapAtPaths_of_radial W e L U hcap
    (stripChartCap_lower_transverse_plateau ψ v a) hend

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
