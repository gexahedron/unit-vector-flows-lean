module

public import JainFirst.Pairwise.NativeCylindricalGraphSupport
public import JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripCore
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Actual full-dart equations in the cylindrical compact coordinates

Assembly is the already constructed diffeomorphism of every original dart,
including poles.  It carries the original zero-H datum and its concrete
`compactData` pullback, with the original physical density and equation.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalGraph

open Floer NativeCylindricalReindex NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)

local notation "Full" => (Dart E → UnitSphere)
local notation "Ifull" => sphereProductModel (Dart E)
local notation "IC" => compactModel edge
local notation "C" => Compact edge
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval

private instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
private instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
private instance : IsManifold Ifull ∞ Full :=
  TauCeti.instIsManifoldPi (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)
private instance : IsManifold (sphereProductModel (RemainingDart edge)) ∞
    (RemainingDart edge → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : RemainingDart edge ↦ 𝓡 2)
    (M := fun _ : RemainingDart edge ↦ UnitSphere)

def assembleC : C(Compact edge, Dart E → UnitSphere) :=
  ⟨assemble edge, (contMDiff_assemble edge).continuous⟩

def coordinatesC : C(Dart E → UnitSphere, Compact edge) :=
  ⟨coordinates edge, (contMDiff_coordinates edge).continuous⟩

def fullMap (f : C(Square, Compact edge)) : C(Square, Dart E → UnitSphere) :=
  (assembleC edge).comp f

def compactMap (f : C(Square, Dart E → UnitSphere)) : C(Square, Compact edge) :=
  (coordinatesC edge).comp f

@[simp] theorem fullMap_compactMap (f : C(Square, Dart E → UnitSphere)) :
    fullMap edge (compactMap edge f) = f := by
  ext z : 1
  exact assemble_coordinates edge _

@[simp] theorem compactMap_fullMap (f : C(Square, Compact edge)) :
    compactMap edge (fullMap edge f) = f := by
  ext z : 1
  exact coordinates_assemble edge _

theorem fullMap_smooth {f : C(Square, Compact edge)}
    (hf : ContMDiffOn IP IC ∞ (stripMap f) closedStrip) :
    ContMDiffOn IP Ifull ∞ (stripMap (fullMap edge f)) closedStrip :=
  (contMDiff_assemble edge).comp_contMDiffOn hf

theorem compactMap_smooth {f : C(Square, Dart E → UnitSphere)}
    (hf : ContMDiffOn IP Ifull ∞ (stripMap f) closedStrip) :
    ContMDiffOn IP IC ∞ (stripMap (compactMap edge f)) closedStrip :=
  (contMDiff_coordinates edge).comp_contMDiffOn hf

theorem fullMap_derivative {f : C(Square, Compact edge)}
    (hf : ContMDiffOn IP IC ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) (v : ℝ × ℝ) :
    mfderiv IP Ifull (stripMap (fullMap edge f)) z v =
      mfderiv IC Ifull (assemble edge) (stripMap f z)
        (mfderiv IP IC (stripMap f) z v) := by
  have ho : IsOpen (openStrip : Set (ℝ × ℝ)) := isOpen_Ioo.preimage continuous_snd
  have hd := ((hf.mono (fun _ h ↦ Ioo_subset_Icc_self h)).mdifferentiableOn
    (by simp)).mdifferentiableAt (ho.mem_nhds hz)
  exact mfderiv_comp_apply z ((contMDiff_assemble edge).mdifferentiable (by simp) _) hd v

/-- Equality of the actual full product forms, on every tangent pair. -/
theorem assemble_area (p : Compact edge) (v w : TangentSpace IC p) :
    (sphereProductForm (Dart E)).eval₂ (assemble edge p)
        (mfderiv IC Ifull (assemble edge) p v)
        (mfderiv IC Ifull (assemble edge) p w) =
      (compactForm edge).eval₂ p v w := by
  have h := congrArg (fun σ : SmoothTwoForm IC C ↦ σ.eval₂ p v w)
    (assemble_mpullback edge)
  rw [SmoothForm.eval₂_mpullback] at h
  exact h

variable (P : StripData (sphereProductForm (Dart E)))
  (hP : ∀ t x, P.hamiltonian (t, x) = 0)

include hP in
theorem fullMap_timeDerivative {f : C(Square, Compact edge)}
    (hf : ContMDiffOn IP IC ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripTimeDerivative P (fullMap edge f) z =
      mfderiv IC Ifull (assemble edge) (stripMap f z)
        (stripTimeDerivative (compactData edge P) f z) := by
  simp only [stripTimeDerivative, fullMap_derivative edge hf hz,
    funext (hP z.2), funext (compactData_hamiltonian edge P z.2),
    SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero]

include hP in
/-- The native physical energy density is unchanged, with all original factors. -/
theorem fullMap_density {f : C(Square, Compact edge)}
    (hf : ContMDiffOn IP IC ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripDensity P (fullMap edge f) z = stripDensity (compactData edge P) f z := by
  unfold stripDensity
  rw [fullMap_derivative edge hf hz, fullMap_timeDerivative edge P hP hf hz]
  exact assemble_area edge _ _ _

include hP in
/-- The complete residual is carried by the actual coordinate derivative. -/
theorem fullMap_residual {f : C(Square, Compact edge)}
    (hf : ContMDiffOn IP IC ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    mfderiv IP Ifull (stripMap (fullMap edge f)) z (1, 0) +
      P.complexStructure.tangentEndomorphism (z.2, stripMap (fullMap edge f) z)
        (stripTimeDerivative P (fullMap edge f) z) =
      mfderiv IC Ifull (assemble edge) (stripMap f z)
        (mfderiv IP IC (stripMap f) z (1, 0) +
          (compactData edge P).complexStructure.tangentEndomorphism (z.2, stripMap f z)
            (stripTimeDerivative (compactData edge P) f z)) := by
  rw [fullMap_derivative edge hf hz, fullMap_timeDerivative edge P hP hf hz,
    map_add, compactData_intertwines]
  rfl

include hP in
/-- The actual two equations are equivalent; the derivative is genuinely invertible. -/
theorem fullMap_equation_iff {f : C(Square, Compact edge)}
    (hf : ContMDiffOn IP IC ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    (mfderiv IP Ifull (stripMap (fullMap edge f)) z (1, 0) +
      P.complexStructure.tangentEndomorphism (z.2, stripMap (fullMap edge f) z)
        (stripTimeDerivative P (fullMap edge f) z) = 0) ↔
    (mfderiv IP IC (stripMap f) z (1, 0) +
      (compactData edge P).complexStructure.tangentEndomorphism (z.2, stripMap f z)
        (stripTimeDerivative (compactData edge P) f z) = 0) := by
  rw [fullMap_residual edge P hP hf hz]
  exact ((coordinateDiffeomorph edge).symm.isInvertible_mfderiv (by simp)
    (x := stripMap f z)).injective.eq_iff' (map_zero _)

end JainFirst.Pairwise.NativeCylindricalGraph
