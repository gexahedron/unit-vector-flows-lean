module

public import JainFirst.Pairwise.CobordismFixedBoundaryCarriers
public import JainFirst.Pairwise.NativeCylindricalTraceMonotonicity
public import JainFirst.Floer.StripQuotientClass
public import JainFirst.SquareThomWinding
import JainFirst.StripCompactnessRelativeCyclesCore
import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import all JainFirst.Floer.StripClassCore
import all TauCeti.Topology.Category.TopPair
import all Mathlib.Topology.Category.TopPair

/-!
# The closed native class on the fixed zero-H cobordism pair

The full end faces of the actual zero-H strips are at the literal
intersection points. Their signed native difference has no marked ends,
and splits into ordinary relative classes on the actual planar-test
support and the actual cylindrical-trace support. The upper class has a
literal relative projection to the already formalized trace pair.
-/

@[expose] public noncomputable section

open CategoryTheory Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise

open Floer GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {N : Type} [MetricSpace N] {R : ℝ} (hR : 0 < R)
  (σ : ℝ → ℝ) (P' : Set ((UnitSphere × UnitSphere) × N)) (rest : Set N)

local notation "𝔐" => CobordismFixedBoundaryAmbient N
local notation "𝔛" => TopCat.of 𝔐
local notation "Lower" => cobordismFixedBoundaryLower σ P'
local notation "Upper" => cobordismFixedBoundaryUpper hR rest
local notation "Labels" => stripLabels Lower Upper
local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- Literal projection of the upper ordinary relative pair to the actual
cylindrical trace. In particular it uses no projection of the lower brane. -/
def mixedStageCobordismUpperTracePairMap :
    TopPair.ofSubset (X := 𝔛) Upper ⟶ cylindricalTracePair hR :=
  TopPair.ofSubsetMap (TopCat.ofHom (show C(𝔐, ℂ × (UnitSphere × UnitSphere)) from ContinuousMap.fst)) (fun _ hz ↦ hz.1)

/-- The projected upper ordinary relative class, retaining the orientation
of the native relative chain. -/
def mixedStageCobordismUpperTraceClass :
    DiscClass (M := 𝔐) Upper →+ ↥((cylindricalTracePair hR).singularHomology Zₘ 2) :=
  (TopPair.singularHomologyMap (mixedStageCobordismUpperTracePairMap hR rest) Zₘ 2).hom.toAddMonoidHom

/-- The factor-area and true tangent Maslov of every projected upper class
are the fully formalized trace pairings, with constant pi and the original
orientation. This is the trace contribution, not the total ambient area. -/
theorem mixedStageCobordismUpperTraceClass_area (hsmall : R < 1 / 8)
    (a : DiscClass (M := 𝔐) Upper) :
    cylindricalTraceRelativeArea hR hsmall (mixedStageCobordismUpperTraceClass hR rest a) =
      Real.pi * (cylindricalTraceRelativeMaslov hR hsmall
        (mixedStageCobordismUpperTraceClass hR rest a) : ℝ) :=
  cylindricalTraceRelativeArea_eq_pi_mul_maslov hR hsmall _

section Actual

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [ChartedSpace H N] [IsManifold I ∞ N]

variable {form : SmoothTwoForm
    (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ)
      (ModelWithCorners.prod (𝓡 2) (𝓡 2))) I) (CobordismFixedBoundaryAmbient N)}
  {data : JainFirst.Floer.StripData form}
  {input output : HamiltonianChord data (cobordismFixedBoundaryLower σ P')
    (cobordismFixedBoundaryUpper hR rest)}

/-- The exact signed closed class of two actual fixed-boundary cobordism
strips, with left end the output and right end the input. -/
def mixedStageCobordismClosedStripDifference (u v : Strip data input output) :
    (PolygonClass.boundary (X := 𝔛) Labels).ker :=
  closedSignedSquareDifference (X := 𝔛) Labels false true u.map v.map
    u.atLower u.atUpper v.atLower v.atUpper
    (fun t ↦ (u.atOutput t).trans (v.atOutput t).symm)
    (fun t ↦ (u.atInput t).trans (v.atInput t).symm)

theorem mixedStageCobordismClosedStripDifference_val (u v : Strip data input output) :
    (mixedStageCobordismClosedStripDifference hR σ P' rest u v).val =
      u.polygonClass - v.polygonClass := by
  rw [u.polygonClass_eq_signedSquareClass, v.polygonClass_eq_signedSquareClass]
  rfl

/-- For the literal zero-H pair these are exactly the squares whose whole
end faces are the constant intersection maps. There is no reference cap,
change of generators, or identification of the two boundary labels. -/
theorem mixedStageCobordismClosedStripDifference_zeroH_ends (u v : Strip data input output)
    (hA : ∀ t x, data.hamiltonian (t, x) = 0) :
    (∀ t, u.map (chordStart, t) = output.val chordStart ∧
          v.map (chordStart, t) = output.val chordStart) ∧
    (∀ t, u.map (chordFinish, t) = input.val chordStart ∧
          v.map (chordFinish, t) = input.val chordStart) := by
  have hu := cobordismFixedBoundary_actual_end_faces hR σ P' rest data hA u
  have hv := cobordismFixedBoundary_actual_end_faces hR σ P' rest data hA v
  exact ⟨fun t ↦ ⟨hu.1 t, hv.1 t⟩, fun t ↦ ⟨hu.2 t, hv.2 t⟩⟩

/-- The actual closed difference splits on just its two labels. This
applies in particular when the rest is the product of the other spherical
factors. The two summands are relative homology classes, not assumed
holomorphic representatives. -/
theorem exists_mixedStageCobordism_discClass_difference [SimplyConnectedSpace N]
    (u v : Strip data input output) :
    ∃ (a : DiscClass (M := 𝔐) Lower) (b : DiscClass (M := 𝔐) Upper),
      (mixedStageCobordismClosedStripDifference hR σ P' rest u v).val =
        PolygonClass.disc (X := 𝔛) Labels false a + PolygonClass.disc (X := 𝔛) Labels true b := by
  let : SimplyConnectedSpace UnitSphere := TauCeti.simplyConnectedSpace_sphere_euclideanSpace
    (n := 2) (by decide)
  let : SimplyConnectedSpace 𝔐 := by
    change SimplyConnectedSpace ((ℂ × (UnitSphere × UnitSphere)) × N)
    infer_instance
  let y : 𝔐 := u.map (chordStart, chordStart)
  let c := mixedStageCobordismClosedStripDifference hR σ P' rest u v
  obtain ⟨q,hq⟩ := StripCompactness.exists_disc_sum_of_simplyConnected
    (X := 𝔛) Labels y false c.val c.property
  exact ⟨q false, q true, hq.trans ((Fintype.sum_bool _).trans (add_comm _ _))⟩

end Actual

end JainFirst.Pairwise
