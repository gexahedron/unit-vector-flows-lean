module

public import JainFirst.Pairwise.NativeCylindricalEndAmbientMap
public import JainFirst.Pairwise.NativeGraphImageCoefficients
public import JainFirst.Pairwise.NativeCylindricalTraceSphereCoefficient
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
import all JainFirst.BackgroundBraneCore
import all JainFirst.Pairwise.NativeGraphBackground
import all JainFirst.Pairwise.HomeomorphCoefficientTransport

/-! Integral upper lifts on the entire actual cylindrical-end family.
The local outgoing sphere map is fixed once. Its literal whole-dart ambient
homeomorphism transports the original stage lift, over the same graph background.
These are cohomological BackgroundBranes, not the analytic BraneData presentations.
Mixed polygon evaluations are chosen once per full label family; no equality of
independently chosen open-polygon normalizations is asserted. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Classical TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.GraphCoefficients

open CoefficientTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
variable {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E)

/-- False is the original stage; true is its image under the SAME actual
selected-edge sphere map. This definition retains the original dart coordinates. -/
def nativeTraceEndUpperSupport (i : Finset E × Bool) : Set (Ambient E) :=
  match i.2 with
  | false => edgeStage i.1
  | true => nativeTraceEdgeEndHomeomorph hR hsmall e '' edgeStage i.1

/-- These coefficient labels are the complete ranges of the original smooth
native parametrizations, not an independently supplied support equality. -/
theorem nativeTraceEndUpperSupport_eq_range (i : Finset E × Bool) :
    nativeTraceEndUpperSupport hR hsmall e i =
      Set.range (nativeTraceEndStageParam hR hsmall e i) := by
  rcases i with ⟨s,b⟩
  cases b
  · exact (range_nativeStageParam s).symm
  · change nativeTraceEdgeEndHomeomorph hR hsmall e '' edgeStage s =
      Set.range (nativeTraceEdgeEndMap hR hsmall e ∘ nativeStageParam s)
    rw [Set.range_comp, range_nativeStageParam]
    have he : (nativeTraceEdgeEndHomeomorph hR hsmall e : Ambient E → Ambient E) =
        nativeTraceEdgeEndMap hR hsmall e :=
      funext (nativeTraceEdgeEndHomeomorph_apply hR hsmall e)
    rw [he]

/-- At the actual outgoing index, the label includes both poles and every
unchanged remaining dart. -/
theorem nativeTraceEndUpperSupport_outgoing (s : Finset E) :
    nativeTraceEndUpperSupport hR hsmall e (insert e s,true) =
      nativeTraceOutgoingStage R s e := by
  rw [nativeTraceEndUpperSupport_eq_range,
    range_nativeTraceEndStageParam_outgoing hR hsmall e s]

abbrev nativeTraceEndUpperPair (i : Finset E × Bool) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (Ambient E))
    (nativeTraceEndUpperSupport hR hsmall e i)

/-- Pull the old integral stage lift through the actual inverse pair map.
There is no choice of a new outgoing character. -/
def nativeTraceEndUpperBrane (i : Finset E × Bool) :
    BackgroundBrane (nativeTraceEndUpperPair hR hsmall e i)
      (ModuleCat.of ℤ (E → ℤ)) (background (E := E)) := by
  rcases i with ⟨s,b⟩
  cases b
  · exact branes G φ (some s)
  · exact imageBrane (edgeStage s) (nativeTraceEdgeEndHomeomorph hR hsmall e)
      ⟨nativeTraceEdgeEndHomotopy hR hsmall e⟩ (branes G φ (some s))

theorem nativeTraceEndUpperBrane_evaluate_false (s : Finset E)
    (B : ↥((stagePair s).singularHomology Zₘ 2)) :
    (nativeTraceEndUpperBrane G φ hR hsmall e (s,false)).evaluate B = stageDegrees s B := by
  change (branes G φ (some s)).evaluate B = _
  exact branes_evaluate G φ (some s) B

/-- The full integer edge vector is evaluated on the ACTUAL returned class.
In particular the selected antidiagonal edge retains its factor two. -/
theorem nativeTraceEndUpperBrane_evaluate_true (s : Finset E)
    (B : ↥((nativeTraceEndUpperPair hR hsmall e (s,true)).singularHomology Zₘ 2)) :
    (nativeTraceEndUpperBrane G φ hR hsmall e (s,true)).evaluate B =
      stageDegrees s (TopPair.singularHomologyMap
        (imagePairIso (edgeStage s) (nativeTraceEdgeEndHomeomorph hR hsmall e)).inv Zₘ 2 B) := by
  change (imageBrane (edgeStage s) (nativeTraceEdgeEndHomeomorph hR hsmall e)
    ⟨nativeTraceEdgeEndHomotopy hR hsmall e⟩ (branes G φ (some s))).evaluate B = _
  rw [imageBrane_evaluate]
  exact branes_evaluate G φ (some s) _

/-- Keep the vertex and all actual end supports distinct in ONE labelled complex. -/
def nativeTraceEndLabels : Option (Finset E × Bool) → Set (Ambient E)
  | none => G.vertexConstraint
  | some i => nativeTraceEndUpperSupport hR hsmall e i

/-- All original labels use the same graph ambient background. -/
def nativeTraceEndBranes (j : Option (Finset E × Bool)) :
    BackgroundBrane (TopPair.ofSubset (X := TopCat.of (Ambient E))
      (nativeTraceEndLabels G hR hsmall e j))
      (ModuleCat.of ℤ (E → ℤ)) (background (E := E)) :=
  match j with
  | none => branes G φ none
  | some i => nativeTraceEndUpperBrane G φ hR hsmall e i

def nativeTraceEndPolygonDegrees :
    PolygonClass (TopCat.of (Ambient E)) (nativeTraceEndLabels G hR hsmall e) →ₗ[ℤ] (E → ℤ) :=
  PolygonClass.evaluate (X := TopCat.of (Ambient E))
    (M := ModuleCat.of ℤ (E → ℤ)) (χ := background (E := E))
    (nativeTraceEndLabels G hR hsmall e)
    (nativeTraceEndBranes G φ hR hsmall e)

/-- The chosen global mixed evaluation retains every actual upper disc character. -/
theorem nativeTraceEndPolygonDegrees_disc (j : Option (Finset E × Bool))
    (B : ↥((TopPair.ofSubset (X := TopCat.of (Ambient E))
      (nativeTraceEndLabels G hR hsmall e j)).singularHomology Zₘ 2)) :
    nativeTraceEndPolygonDegrees G φ hR hsmall e
      (PolygonClass.disc (X := TopCat.of (Ambient E))
        (nativeTraceEndLabels G hR hsmall e) j B) =
      (nativeTraceEndBranes G φ hR hsmall e j).evaluate B :=
  PolygonClass.evaluate_disc (X := TopCat.of (Ambient E))
    (M := ModuleCat.of ℤ (E → ℤ)) (χ := background (E := E))
    (nativeTraceEndLabels G hR hsmall e) (nativeTraceEndBranes G φ hR hsmall e) j B

theorem nativeTraceEndPolygonDegrees_absolute (B : IntegralSecondHomology (Ambient E)) :
    nativeTraceEndPolygonDegrees G φ hR hsmall e
      (PolygonClass.absolute (X := TopCat.of (Ambient E))
        (nativeTraceEndLabels G hR hsmall e) B) = ambientDegrees B := by
  erw [nativeTraceEndPolygonDegrees, PolygonClass.evaluate_absolute]
  exact ConcreteCategory.congr_hom
    (IntegralCoefficients.ambientBackground_kronecker (TopCat.of (Ambient E))
      (ModuleCat.of ℤ (E → ℤ)) ambient_homologyOne_zero ambientDegrees) B

variable (h : Ambient E ≃ₜ Ambient E)
    (H : ContinuousMap.Homotopic (ContinuousMap.id (Ambient E)) (h : C(Ambient E,Ambient E)))

/-- Only the lower vertex moves in the final Hamiltonian frame. The newly
constructed outgoing upper lift is retained exactly. -/
def nativeTraceEndImageLabels : Option (Finset E × Bool) → Set (Ambient E)
  | none => h '' G.vertexConstraint
  | some i => nativeTraceEndUpperSupport hR hsmall e i

def nativeTraceEndImageBranes (j : Option (Finset E × Bool)) :
    BackgroundBrane (TopPair.ofSubset (X := TopCat.of (Ambient E))
      (nativeTraceEndImageLabels G hR hsmall e h j))
      (ModuleCat.of ℤ (E → ℤ)) (background (E := E)) :=
  match j with
  | none => imageBrane G.vertexConstraint h H (branes G φ none)
  | some i => nativeTraceEndUpperBrane G φ hR hsmall e i

/-- One mixed normalization is used for every end member in the final frame. -/
def nativeTraceEndImagePolygonDegrees :
    PolygonClass (TopCat.of (Ambient E)) (nativeTraceEndImageLabels G hR hsmall e h) →ₗ[ℤ] (E → ℤ) :=
  PolygonClass.evaluate (X := TopCat.of (Ambient E))
    (M := ModuleCat.of ℤ (E → ℤ)) (χ := background (E := E))
    (nativeTraceEndImageLabels G hR hsmall e h)
    (nativeTraceEndImageBranes G φ hR hsmall e h H)

theorem nativeTraceEndImagePolygonDegrees_disc (j : Option (Finset E × Bool))
    (B : ↥((TopPair.ofSubset (X := TopCat.of (Ambient E))
      (nativeTraceEndImageLabels G hR hsmall e h j)).singularHomology Zₘ 2)) :
    nativeTraceEndImagePolygonDegrees G φ hR hsmall e h H
      (PolygonClass.disc (X := TopCat.of (Ambient E))
        (nativeTraceEndImageLabels G hR hsmall e h) j B) =
      (nativeTraceEndImageBranes G φ hR hsmall e h H j).evaluate B :=
  PolygonClass.evaluate_disc (X := TopCat.of (Ambient E))
    (M := ModuleCat.of ℤ (E → ℤ)) (χ := background (E := E))
    (nativeTraceEndImageLabels G hR hsmall e h)
    (nativeTraceEndImageBranes G φ hR hsmall e h H) j B

theorem nativeTraceEndImagePolygonDegrees_absolute (B : IntegralSecondHomology (Ambient E)) :
    nativeTraceEndImagePolygonDegrees G φ hR hsmall e h H
      (PolygonClass.absolute (X := TopCat.of (Ambient E))
        (nativeTraceEndImageLabels G hR hsmall e h) B) = ambientDegrees B := by
  erw [nativeTraceEndImagePolygonDegrees, PolygonClass.evaluate_absolute]
  exact ConcreteCategory.congr_hom
    (IntegralCoefficients.ambientBackground_kronecker (TopCat.of (Ambient E))
      (ModuleCat.of ℤ (E → ℤ)) ambient_homologyOne_zero ambientDegrees) B

end JainFirst.Pairwise.GraphCoefficients
