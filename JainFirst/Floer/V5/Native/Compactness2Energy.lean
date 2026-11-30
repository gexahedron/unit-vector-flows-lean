module

public import JainFirst.Floer.V5.Native.Compactness2Curvature
public import JainFirst.Floer.V5.Native.Compactness2Monotonicity
import all JainFirst.Floer.V5.Native.Compactness2Curvature
import all JainFirst.Floer.V5.Native.Compactness2Monotonicity
import all JainFirst.Floer.V5.Native.CompactnessBounds
import all JainFirst.Floer.V5_1.Energy
import all JainFirst.Floer.V5_1.Regularity
import all JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V5.TreedDisks
import all JainFirst.Floer.V5.Counts
import Mathlib.Topology.Order.Compact

/-!
# Native curvature allowances and the full integer index reduction

The allowance is the integral of the maximum of the literal absolute curvature
over the compact target. Its integrability is proved from interior support. It
controls every actual component and tree, including raw maps without a PDE.

The final theorem targets the literal V5.1 `EnergyControl`. Its remaining inputs
are the native area/class comparison, the full integer relative Fredholm index
comparison, and a uniform sum of these geometric allowances on the actual good
low-index trees. Parity alone is insufficient. No such comparison or uniform
family budget is hidden in a structure field or claimed proved here.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators Topology
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace JainFirst.Floer.V5_1.NativeCompactness

open V5

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : InteriorHamiltonians (E := E))

/-- The pointwise largest absolute native curvature over the actual target. -/
def curvatureEnvelope {n : ℕ} (X : Fin (n + 1) → Option V2.Label)
    (d : PolygonDomain n) (z : ℂ) : ℝ :=
  sSup ((fun p : Dart E → UnitSphere ↦ |hamiltonianCurvature K n X d z p|) '' univ)

/-- The curvature maximum is continuous on the open disc. This is a consequence
of joint curvature regularity and compactness, rather than an extra assumption. -/
theorem curvatureEnvelope_continuousOn (h : InteriorSupported D K)
    {n : ℕ} (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) :
    ContinuousOn (curvatureEnvelope K X d) openDisc := by
  obtain ⟨R, hR, hEq⟩ := exists_continuous_curvature_extension D K h X d
  have hc := IsCompact.continuous_sSup
    (isCompact_univ : IsCompact (univ : Set (Dart E → UnitSphere)))
    (f := fun z p ↦ |R (z, p)|) hR.abs
  apply hc.continuousOn.congr
  intro z hz
  simp only [curvatureEnvelope]
  simp_rw [hEq z hz]

/-- Every target value is bounded by the genuine curvature maximum. -/
theorem abs_curvature_le_envelope (h : InteriorSupported D K)
    {n : ℕ} (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    {z : ℂ} (hz : z ∈ openDisc) (p : Dart E → UnitSphere) :
    |hamiltonianCurvature K n X d z p| ≤ curvatureEnvelope K X d z := by
  obtain ⟨B, -, hB⟩ := exists_component_curvature_bound D K h X d
  apply le_csSup
  · exact ⟨B, fun r ⟨q, _, hr⟩ ↦ hr ▸ hB z hz q⟩
  · exact mem_image_of_mem _ (mem_univ p)

/-- On a fixed component the actual curvature maximum is nonnegative and bounded. -/
theorem exists_curvatureEnvelope_bound (h : InteriorSupported D K)
    {n : ℕ} (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) :
    ∃ B > (0 : ℝ), ∀ z ∈ openDisc, 0 ≤ curvatureEnvelope K X d z ∧
      curvatureEnvelope K X d z ≤ B := by
  obtain ⟨B, hB, hbound⟩ := exists_component_curvature_bound D K h X d
  refine ⟨B, hB, fun z hz ↦ ⟨?_, ?_⟩⟩
  · exact (abs_nonneg _).trans (abs_curvature_le_envelope D K h X d hz
      (fun _ ↦ roundSphereNorth))
  · apply csSup_le (Set.image_nonempty.2 Set.univ_nonempty)
    rintro r ⟨p, -, rfl⟩
    exact hbound z hz p

/-- The canonical map-independent curvature allowance is integrable. -/
theorem curvatureEnvelope_integrable (h : InteriorSupported D K)
    {n : ℕ} (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) :
    IntegrableOn (curvatureEnvelope K X d) openDisc := by
  obtain ⟨B, -, hB⟩ := exists_curvatureEnvelope_bound D K h X d
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict openDisc) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (isBounded_ball.measure_lt_top : volume openDisc < ⊤)⟩
  apply (integrable_const B).mono'
    ((curvatureEnvelope_continuousOn D K h X d).aestronglyMeasurable
      isOpen_ball.measurableSet)
  apply ae_restrict_of_forall_mem isOpen_ball.measurableSet
  intro z hz
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hB z hz).1] using (hB z hz).2

/-- Any continuous component has cost at most its canonical allowance. -/
theorem component_curvature_cost_le_envelope (h : InteriorSupported D K)
    {n : ℕ} (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    {u : ℂ → Dart E → UnitSphere} (hu : ContinuousOn u openDisc) :
    (∫ z in openDisc, |hamiltonianCurvature K n X d z (u z)|) ≤
      ∫ z in openDisc, curvatureEnvelope K X d z :=
  setIntegral_mono_on (component_curvature_integrable D K h X d hu).abs
    (curvatureEnvelope_integrable D K h X d) isOpen_ball.measurableSet
    (fun z hz ↦ abs_curvature_le_envelope D K h X d hz (u z))

/-- A smooth compact family of extensions of the actual K coefficients has a
uniform integrated curvature allowance. Neither a map-dependent bound nor a
curvature-convergence premise is assumed. Normalized compact domain families
and their extensions must still be constructed for stable native trees. -/
theorem exists_uniform_allowance_of_compact_family (h : InteriorSupported D K)
    {P H W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {J : ModelWithCorners ℝ W H}
    [TopologicalSpace P] [ChartedSpace H P] [IsManifold J 1 P]
    {n : ℕ} (X : Fin (n + 1) → Option V2.Label) (d : P → PolygonDomain n)
    (s t : P → ℂ → (Dart E → UnitSphere) → ℝ)
    (hs : ContMDiff ((J.prod 𝓘(ℝ, ℂ)).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞
      (fun q : (P × ℂ) × (Dart E → UnitSphere) ↦ s q.1.1 q.1.2 q.2))
    (ht : ContMDiff ((J.prod 𝓘(ℝ, ℂ)).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞
      (fun q : (P × ℂ) × (Dart E → UnitSphere) ↦ t q.1.1 q.1.2 q.2))
    {A : Set P} (hA : IsCompact A)
    (hmatch : ∀ p ∈ A, ∀ z ∈ openDisc,
      s p z = K.realPart n X (d p) z ∧ t p z = K.imagPart n X (d p) z) :
    ∃ C > (0 : ℝ), ∀ p ∈ A,
      (∫ z in openDisc, curvatureEnvelope K X (d p) z) ≤ C := by
  let B := sphereProductModel (Dart E)
  have hcoord : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod B)
      ((J.prod 𝓘(ℝ, ℂ)).prod B) ∞
      (fun q : (P × (ℝ × ℝ)) × (Dart E → UnitSphere) ↦
        ((q.1.1, Complex.equivRealProdCLM.symm q.1.2), q.2)) :=
    (contMDiff_fst.fst.prodMk (Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
      contMDiff_fst.snd)).prodMk contMDiff_snd
  let R := fun q : (P × ℂ) × (Dart E → UnitSphere) ↦
    (sphereProductForm (Dart E)).hamiltonianCurvature
      (fun r ↦ s q.1.1 (Complex.equivRealProdCLM.symm r))
      (fun r ↦ t q.1.1 (Complex.equivRealProdCLM.symm r))
      (Complex.equivRealProdCLM q.1.2) q.2
  have hω := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  have hR : Continuous R :=
    (hω.contMDiff_hamiltonianCurvature_family (J := J) (n := 0) (by simp)
      (Ks := fun p r ↦ s p (Complex.equivRealProdCLM.symm r))
      (Kt := fun p r ↦ t p (Complex.equivRealProdCLM.symm r))
      ((hs.comp hcoord).of_le (by simp)) ((ht.comp hcoord).of_le (by simp))).continuous.comp
        ((continuous_fst.fst.prodMk
          (Complex.equivRealProdCLM.continuous.comp continuous_fst.snd)).prodMk continuous_snd)
  have hEq (p : P) (hp : p ∈ A) (z : ℂ) (hz : z ∈ openDisc)
      (x : Dart E → UnitSphere) : R ((p, z), x) = hamiltonianCurvature K n X (d p) z x := by
    have hs' : ContMDiff (𝓘(ℝ, ℂ).prod B) 𝓘(ℝ) ∞ (uncurry (s p)) :=
      hs.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
    have ht' : ContMDiff (𝓘(ℝ, ℂ).prod B) 𝓘(ℝ) ∞ (uncurry (t p)) :=
      ht.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
    dsimp only [R]
    rw [curvature_realCoordinates hs' ht', curvature_eq_fderiv K X (d p) hz]
    have hsG : (fun w ↦ s p w x) =ᶠ[𝓝 z] fun w ↦ K.realPart n X (d p) w x :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
        congrFun (hmatch p hp w hw).1 x
    have htG : (fun w ↦ t p w x) =ᶠ[𝓝 z] fun w ↦ K.imagPart n X (d p) w x :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
        congrFun (hmatch p hp w hw).2 x
    rw [hsG.fderiv_eq, htG.fderiv_eq, (hmatch p hp z hz).1, (hmatch p hp z hz).2]
  have hcompact := (hA.prod (isCompact_closedBall (0 : ℂ) 1)).prod
    (isCompact_univ : IsCompact (univ : Set (Dart E → UnitSphere)))
  obtain ⟨B₀, hB₀⟩ := hcompact.exists_bound_of_continuousOn hR.continuousOn
  let b := max B₀ 0 + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hbound p (hp : p ∈ A) z (hz : z ∈ openDisc) :
      0 ≤ curvatureEnvelope K X (d p) z ∧ curvatureEnvelope K X (d p) z ≤ b := by
    refine ⟨(abs_nonneg _).trans
      (abs_curvature_le_envelope D K h X (d p) hz (fun _ ↦ roundSphereNorth)), ?_⟩
    apply csSup_le (Set.image_nonempty.2 Set.univ_nonempty)
    rintro r ⟨x, -, rfl⟩
    dsimp only
    rw [← hEq p hp z hz x, ← Real.norm_eq_abs]
    exact (hB₀ ((p, z), x) ⟨⟨hp, ball_subset_closedBall hz⟩, mem_univ _⟩).trans
      (by dsimp [b]; linarith [le_max_left B₀ 0])
  refine ⟨b * (volume.real openDisc + 1), by positivity, fun p hp ↦ ?_⟩
  have hle := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℂ))
    isBounded_ball.measure_lt_top (f := curvatureEnvelope K X (d p))
    (fun z hz ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hbound p hp z hz).1]
        using (hbound p hp z hz).2)
  have hnn : 0 ≤ ∫ z in openDisc, curvatureEnvelope K X (d p) z :=
    setIntegral_nonneg isOpen_ball.measurableSet (fun z hz ↦ (hbound p hp z hz).1)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hle
  exact hle.trans (by nlinarith)

omit [Fintype E] in
private theorem continuousOn_closedExtension (u : C(closedDisc, Dart E → UnitSphere)) :
    ContinuousOn (closedExtension u) openDisc := by
  have hc : ContinuousOn (closedExtension u) closedDisc := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : closedDisc ↦ closedExtension u z)
    have heq : (fun z : closedDisc ↦ closedExtension u z) = u := by
      funext z
      simp only [closedExtension, dite_eq_left z.property]
    rw [heq]
    exact u.continuous
  exact hc.mono ball_subset_closedBall

/-- Sum of map-independent curvature allowances over the actual tree domains. -/
def treeCurvatureAllowance {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) : ℝ :=
  ∑ v, ∫ z in openDisc, curvatureEnvelope K (X ∘ u.shape.position v) (u.domain v) z

/-- Every raw tree has cost at most its actual domain allowance, without a PDE premise. -/
theorem treeCurvatureCost_le_allowance (h : InteriorSupported D K)
    {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) :
    treeCurvatureCost K u ≤ treeCurvatureAllowance K u := by
  apply Finset.sum_le_sum
  intro v _
  exact component_curvature_cost_le_envelope D K h _ _
    (continuousOn_closedExtension (u.map v))

/-- Pure Morse trajectories have zero curvature allowance. -/
def rawCurvatureAllowance : ∀ n X, RawConfiguration (V := V) (E := E) n X → ℝ
  | 0, _, u => treeCurvatureAllowance K u
  | 1, _, .inl u => treeCurvatureAllowance K u
  | 1, _, .inr _ => 0
  | _ + 2, _, u => treeCurvatureAllowance K u

/-- The literal raw curvature cost is bounded by the corresponding geometric allowance. -/
theorem raw_curvature_cost_le_allowance (h : InteriorSupported D K) (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label) (u : RawConfiguration (V := V) (E := E) n X) :
    (rawEnergyCost D K n X u).2 ≤ rawCurvatureAllowance K n X u := by
  cases n with
  | zero => exact treeCurvatureCost_le_allowance D K h u
  | succ n => cases n with
    | zero => cases u with
      | inl u => exact treeCurvatureCost_le_allowance D K h u
      | inr u => simp [rawEnergyCost, rawCurvatureAllowance]
    | succ n => exact treeCurvatureCost_le_allowance D K h u

variable (φ : ∀ v, Fin 3 ≃ G.Incident v) (F : FlowData (V := V) (E := E))

/-- Actual class-area and full integer relative-index comparisons, together with
a uniform geometric curvature allowance, imply exactly the root's energy card.
The three displayed comparisons are open geometric inputs, not assumed energy bounds. -/
theorem energyControl_of_closedMaslov_and_allowance
    (A : NativeAnalyticData D K φ F) (hsupport : InteriorSupported D K)
    (area : HybridClass (G := G) (g := g) →+ ℝ)
    (μ : ClosedLabelledClass (X := TopCat.of (Dart E → UnitSphere))
      (decoratedLabels G g) →+ ℤ)
    (hmono : ∀ β : ClosedLabelledClass (X := TopCat.of (Dart E → UnitSphere))
      (decoratedLabels G g),
      area β.val = Real.pi * (μ β : ℝ))
    (harea : ∀ n X x z (u : NativeConfiguration D K φ F (n + 1) X x z),
      GoodRepresentative D K φ F u →
      rawArea (n + 1) X (rawConfiguration D K φ F (n + 1) X x z u) =
        area (nativeClass D K φ F (n + 1) X x z u))
    (hindex : ∀ n X x z (u v : NativeConfiguration D K φ F (n + 1) X x z),
      GoodRepresentative D K φ F u → GoodRepresentative D K φ F v →
      ∃ β : ClosedLabelledClass (X := TopCat.of (Dart E → UnitSphere))
        (decoratedLabels G g),
        β.val = nativeClass D K φ F (n + 1) X x z u -
          nativeClass D K φ F (n + 1) X x z v ∧
        μ β = quotientIndex D K φ F A u - quotientIndex D K φ F A v)
    (hbudget : ∀ n X x z, ∃ C > (0 : ℝ),
      ∀ u : NativeConfiguration D K φ F (n + 1) X x z,
        GoodRepresentative D K φ F u →
        (quotientIndex D K φ F A u = 0 ∨ quotientIndex D K φ F A u = 1) →
        rawCurvatureAllowance K (n + 1) X
          (rawConfiguration D K φ F (n + 1) X x z u) ≤ C) :
    EnergyControl D K φ F A := by
  apply energyControl_of_area_curvature_bounds D K φ F A hsupport
  intro n X x z
  classical
  obtain ⟨C, hC, hbudget⟩ := hbudget n X x z
  by_cases hex : ∃ u : NativeConfiguration D K φ F (n + 1) X x z,
      GoodRepresentative D K φ F u ∧
      (quotientIndex D K φ F A u = 0 ∨ quotientIndex D K φ F A u = 1)
  · obtain ⟨v, hvgood, hvindex⟩ := hex
    let B := |area (nativeClass D K φ F (n + 1) X x z v)| + Real.pi + C + 1
    refine ⟨B, by dsimp [B]; positivity, fun u hugood huindex ↦ ?_⟩
    obtain ⟨β, hβ, hβindex⟩ := hindex n X x z u v hugood hvgood
    have hdiff : area (nativeClass D K φ F (n + 1) X x z u) -
        area (nativeClass D K φ F (n + 1) X x z v) = Real.pi *
          ((quotientIndex D K φ F A u - quotientIndex D K φ F A v : ℤ) : ℝ) := by
      rw [← map_sub, ← hβ, hmono, hβindex]
    have hsmall : |area (nativeClass D K φ F (n + 1) X x z u) -
        area (nativeClass D K φ F (n + 1) X x z v)| ≤ Real.pi := by
      rw [hdiff]
      rcases huindex with huindex | huindex <;>
        rcases hvindex with hvindex | hvindex <;>
        simp [huindex, hvindex, abs_of_pos Real.pi_pos, Real.pi_pos.le]
    constructor
    · rw [harea n X x z u hugood]
      have h := abs_add_le (area (nativeClass D K φ F (n + 1) X x z u) -
        area (nativeClass D K φ F (n + 1) X x z v))
        (area (nativeClass D K φ F (n + 1) X x z v))
      dsimp only [B]
      rw [sub_add_cancel] at h
      linarith
    · have h := (raw_curvature_cost_le_allowance D K hsupport (n + 1) X
        (rawConfiguration D K φ F (n + 1) X x z u)).trans (hbudget u hugood huindex)
      dsimp only [B]
      linarith [abs_nonneg (area (nativeClass D K φ F (n + 1) X x z v)), Real.pi_pos]
  · exact ⟨1, zero_lt_one, fun u hugood huindex ↦ (hex ⟨u, hugood, huindex⟩).elim⟩

end JainFirst.Floer.V5_1.NativeCompactness
