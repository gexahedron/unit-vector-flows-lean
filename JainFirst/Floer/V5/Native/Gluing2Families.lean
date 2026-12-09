module

public import JainFirst.Floer.V5.Native.Gluing2Parameters
public import JainFirst.Floer.V5.Native.Gluing2FlowExtensions
public import JainFirst.Floer.V5.Native.FredholmNative
import all JainFirst.Floer.V5.Native.GluingRealization
import all JainFirst.Floer.V5_1.Regularity
import all JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V5.TreedDisks

/-!
# Continuous correction families for the same native V5.1 equation

Bounded linear trivializations put the varying native source and target completions
in fixed Banach spaces. Newton's estimates then give a continuous correction family.
The actual observed section and zero bootstrap recover native trees. Complete flow
extensions remove the extra off-interval ODE premise, and preservation of all the
coordinates defining the native topology proves continuity of the resulting native
family.

The trivializations, estimates, geometric zero bootstrap and observed-section identity
are explicit hypotheses. This is forward parameter dependence only. Gauge separation,
inverse gluing and coverage of Gromov neighbourhoods are not consequences of it.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V5.NativeGluing

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : V5_1.InteriorHamiltonians (E := E)) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (F : FlowData (V := V) (E := E))

/-- The existing inclusion of tree solutions is continuous also in the unary sum topology. -/
theorem continuous_nativeTree (n : ℕ) (X : Fin (n + 1) → Option V2.Label) x z :
    Continuous (nativeTree D K φ F n X x z) := by
  cases n with
  | zero => exact continuous_id
  | succ n => cases n with
    | zero => exact continuous_inl
    | succ n => exact continuous_id

/-- The actual nonlinear section transported through bounded linear source and target
coordinates. No new operator or unproved analytic field is introduced. -/
def coordinateSection {P B Y : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label}
    (A : P → V5_1.NativeOperatorChart (V := V) (E := E) n X)
    (eB : ∀ p, B ≃L[ℝ] (A p).source) (eY : ∀ p, Y ≃L[ℝ] (A p).target)
    (p : P) (b : B) : Y :=
  (eY p).symm ((A p).nonlinear (eB p b))

/-- NFRD's dense-core realization identifies the derivative in bounded coordinates with
the same actual native operator used by its Fredholm and index theorems. -/
theorem coordinateSection_fderiv {P B Y : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (A : P → V5_1.NativeOperatorChart (V := V) (E := E) n X)
    (eB : ∀ p, B ≃L[ℝ] (A p).source) (eY : ∀ p, Y ≃L[ℝ] (A p).target)
    (p : P) {u : V5_1.NativeConfiguration D K φ F n X x z}
    (hA : (A p).Realizes D K φ F x z u) :
    fderiv ℝ (coordinateSection A eB eY p) 0 =
      (eY p).symm.toContinuousLinearMap.comp
        ((A p).linearization.comp (eB p).toContinuousLinearMap) := by
  have hd := ((A p).dense_core_differentiableAt D K φ F hA).2
  have hd' : DifferentiableAt ℝ (A p).nonlinear (eB p 0) := by
    simpa only [map_zero] using hd
  have hinner := hd'.hasFDerivAt.comp (0 : B) (eB p).hasFDerivAt
  have houter := (eY p).symm.hasFDerivAt.comp (0 : B) hinner
  have heq : coordinateSection A eB eY p =
      (eY p).symm ∘ (A p).nonlinear ∘ eB p := rfl
  rw [heq]
  simpa only [map_zero] using houter.fderiv

/-- A parameter-dependent Newton construction gives continuous actual native solutions.
The conclusion uses the physical equality and the pre-existing native topology. It does
not identify different gluing parameters or assert inverse-gluing surjectivity. -/
theorem exists_continuous_native_family
    {P B Y : Type*} [TopologicalSpace P]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {n : ℕ}
    (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n)))
    (A : P → V5_1.NativeOperatorChart (V := V) (E := E) n X)
    (eB : ∀ p, B ≃L[ℝ] (A p).source) (eY : ∀ p, Y ≃L[ℝ] (A p).target)
    (T : P → B → TreedMap (V := V) (E := E) X)
    (S : P → Y →L[ℝ] B) (U : Set P) {H C r : ℝ}
    (hF : SmoothFlows F) (hH : 0 ≤ H) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hsmall : 8 * H * C * r ≤ 1)
    (hraw : ∀ p b, (A p).raw (eB p b) = rawTree n X (T p b))
    (hT : ContinuousOn (uncurry T) (U ×ˢ closedBall (0 : B) r))
    (hbootstrap : ∀ p ∈ U, ∀ b ∈ closedBall (0 : B) r,
      coordinateSection A eB eY p b = 0 → V5_1.TreedAdmissible D K φ X x z (T p b))
    (hsection : ∀ p ∈ U, ∀ b ∈ closedBall (0 : B) r,
      coordinateSection A eB eY p b = 0 → ∀ s,
        (A p).observe ((A p).nonlinear (eB p b)) s = (A p).frame (eB p b) s
          (V5_1.nativeResidual D K φ F n X ((A p).raw (eB p b)) s))
    (hdiff : ∀ p ∈ U, ∀ b ∈ closedBall (0 : B) r,
      DifferentiableAt ℝ (coordinateSection A eB eY p) b ∧
        ‖fderiv ℝ (coordinateSection A eB eY p) b -
          fderiv ℝ (coordinateSection A eB eY p) 0‖ ≤ C * ‖b‖)
    (herror : ∀ p ∈ U, ‖(fderiv ℝ (coordinateSection A eB eY p) 0).comp (S p) -
      ContinuousLinearMap.id ℝ Y‖ ≤ 1 / 2)
    (hS : ∀ p ∈ U, ‖S p‖ ≤ H)
    (hdefect : ∀ p ∈ U, (2 * H) * ‖coordinateSection A eB eY p 0‖ ≤ r / 2)
    (hfc : ∀ b ∈ closedBall (0 : B) r,
      ContinuousOn (fun p ↦ coordinateSection A eB eY p b) U)
    (hLc : ContinuousOn (fun p ↦ fderiv ℝ (coordinateSection A eB eY p) 0) U)
    (hSc : ContinuousOn S U) :
    ∃ (Q : P → Y →L[ℝ] B) (b : P → B)
      (u : U → V5_1.NativeConfiguration D K φ F n X x z),
      ContinuousOn Q U ∧ ContinuousOn b U ∧ Continuous u ∧ ∀ p : U,
        (fderiv ℝ (coordinateSection A eB eY p.val) 0).comp (Q p.val) =
          ContinuousLinearMap.id ℝ Y ∧ ‖Q p.val‖ ≤ 2 * H ∧
        b p.val ∈ closedBall (0 : B) r ∧ b p.val ∈ (Q p.val).range ∧
        (A p.val).nonlinear (eB p.val (b p.val)) = 0 ∧
        V5_1.PhysicallyEqual ((A p.val).raw (eB p.val (b p.val)))
          (V5_1.rawConfiguration D K φ F n X x z (u p)) ∧
        ‖b p.val‖ ≤ 4 * H * ‖coordinateSection A eB eY p.val 0‖ ∧
        (∀ c ∈ closedBall (0 : B) r, c ∈ (Q p.val).range →
          coordinateSection A eB eY p.val c = 0 → c = b p.val) := by
  let f := coordinateSection A eB eY
  let L := fun p ↦ fderiv ℝ (f p) 0
  let Q := fun p ↦ neumannRightInverse (L p) (S p)
  have hLQ p (hp : p ∈ U) : (L p).comp (Q p) = ContinuousLinearMap.id ℝ Y :=
    (neumannRightInverse_spec (L p) (S p) (by linarith [herror p hp])).1
  have hQ p (hp : p ∈ U) : ‖Q p‖ ≤ 2 * H :=
    (neumannRightInverse_norm_le (L p) (S p) (herror p hp)).trans (by gcongr; exact hS p hp)
  have hQc : ContinuousOn Q U := by
    apply continuousOn_iff_continuous_domRestrict.2
    apply continuous_iff_continuousAt.2
    intro p
    exact continuousAt_neumannRightInverse (hLc.domRestrict.continuousAt)
      (hSc.domRestrict.continuousAt) (by linarith [herror p.val p.property])
  have hquad p (hp : p ∈ U) (b c : B) (hb : b ∈ closedBall (0 : B) r)
      (hc : c ∈ closedBall (0 : B) r) :
      ‖StripGluing.remainder (f p) (L p) b - StripGluing.remainder (f p) (L p) c‖ ≤
        C * (‖b‖ + ‖c‖) * ‖b - c‖ :=
    StripGluing.quadratic_estimate_of_derivative_bound hC
      (fun a ha ↦ (hdiff p hp a ha).1) (fun a ha ↦ (hdiff p hp a ha).2) hb hc
  have hsm : 4 * (2 * H) * C * r ≤ 1 := by nlinarith
  obtain ⟨b, hbc, hb⟩ := exists_continuous_slice_zeros f L Q U (by positivity) hC hr hsm
    hLQ hQ (fun p hp a ha c hc ↦ hquad p hp a c ha hc) hdefect hfc hLc hQc
  have hz p (hp : p ∈ U) : (A p).nonlinear (eB p (b p)) = 0 := by
    apply (eY p).symm.injective
    simpa only [f, coordinateSection, map_zero] using (hb p hp).2.2.1
  have hres p (hp : p ∈ U) : V5_1.treeResidual D K φ F (T p (b p)) = 0 := by
    funext s
    change V5_1.treeResidual D K φ F (T p (b p)) s = 0
    apply ((A p).frame (eB p (b p)) s).injective
    rw [← nativeResidual_rawTree D K φ F n X, ← hraw, map_zero,
      ← hsection p hp (b p) (hb p hp).1 (hb p hp).2.2.1 s, hz p hp, map_zero]
    rfl
  have hex (p : U) := exists_tree_of_residual_zero_smoothFlows D K φ hF
    (T p.val (b p.val))
    (hbootstrap p.val p.property (b p.val) (hb p.val p.property).1
      (hb p.val p.property).2.2.1) (hres p.val p.property)
  let v : U → V5_1.TreeConfiguration D K φ F X x z := fun p ↦ (hex p).choose
  have hTc : Continuous (fun p : U ↦ T p.val (b p.val)) :=
    hT.comp_continuous (continuous_subtype_val.prodMk hbc.domRestrict)
      (fun p ↦ ⟨p.property, (hb p.val p.property).1⟩)
  have hvc : Continuous v := by
    apply Continuous.subtype_mk
    apply continuous_of_treeCoordinates
    exact (continuous_treeCoordinates.comp hTc).congr fun p ↦ (hex p).choose_spec.2.symm
  refine ⟨Q, b, fun p ↦ nativeTree D K φ F n X x z (v p), hQc, hbc,
    (continuous_nativeTree D K φ F n X x z).comp hvc, ?_⟩
  intro p
  refine ⟨hLQ p.val p.property, hQ p.val p.property, (hb p.val p.property).1,
    (hb p.val p.property).2.1, hz p.val p.property, ?_, ?_,
    (hb p.val p.property).2.2.2.2.1⟩
  · rw [hraw, rawConfiguration_nativeTree]
    exact (hex p).choose_spec.1
  · simpa only [show 2 * (2 * H) = 4 * H by ring] using (hb p.val p.property).2.2.2.1

end JainFirst.Floer.V5.NativeGluing
