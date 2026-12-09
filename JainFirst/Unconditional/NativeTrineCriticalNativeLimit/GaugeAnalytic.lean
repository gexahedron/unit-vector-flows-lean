module

public import JainFirst.Unconditional.DiscGaugeClauses.ConsumerFit
public import JainFirst.Unconditional.Extraction.StripChainConvergence
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.UnaryStripPerturbations

/-!
# Fixed-gauge analytic clauses for a constructed critical-disc limit

These generic helpers concern the original explicit unary data and the same
level/boundary-window gauges used by the constructed two-component disc
building. The external ends are retained explicitly at the main root, with
external output zero assigned to root vertex zero and its end zero.

This supports existence of the chosen canonical limit. It does not identify
an arbitrary supplied full-building limit with that canonical building.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeTrineCriticalNativeLimit

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.DiscGaugeClauses

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I M}

/-- Exact unary gauge invariance holds on every sublocus of the root surface,
with all derivatives taken within that same sublocus. No limiting equation
or root-equation conclusion is supplied as a hypothesis. -/
theorem equationConverges_levelGauge_on {a b : O} (hP : UnaryStripData D a b)
    (dseq : ℕ → PolygonDomain 1) (d' : PolygonDomain 1) (cs : ℕ → ℝ)
    (Λ : Set ℂ) (hΛ : Λ ⊆ d'.surface) :
    EquationConverges (I := I)
      (fun m ↦ NativeInterface.oneForm (D.polygonData 1 ![a, b] (dseq m)))
      (fun m w ↦ ((D.polygonData 1 ![a, b] (dseq m)).complexStructure w).toEndomorphism)
      (fun z w x ↦ NativeInterface.oneForm (D.polygonData 1 ![a, b] d') z w x)
      (fun w ↦ ((D.polygonData 1 ![a, b] d').complexStructure w).toEndomorphism)
      (fun m ↦ levelGauge (dseq m) d' (cs m)) Λ := by
  intro x K _ hKS k
  refine ⟨fun w _ ↦ ?_, ?_⟩
  · dsimp only
    refine tendstoUniformlyOn_of_eqOn fun m q hq ↦
      iteratedFDerivWithin_congr (fun q' hq' ↦ ?_) (hKS hq) k
    have hz := hΛ (mem_prod.1 hq').1
    change NativeInterface.oneForm (D.polygonData 1 ![a, b] (dseq m))
        (affineRead (levelGauge (dseq m) d' (cs m)) q'.1)
        (fderiv ℝ (affineRead (levelGauge (dseq m) d' (cs m))) q'.1 w) _ =
      NativeInterface.oneForm (D.polygonData 1 ![a, b] d') q'.1 w _
    rw [hP, hP]
    unfold NativeInterface.oneForm
    rw [polygonData_oneForm, polygonData_oneForm,
      unaryTime_differential_affineRead_levelGauge _ _ _ hz,
      unaryTime_affineRead_levelGauge _ _ _ hz]
  · refine tendstoUniformlyOn_of_eqOn fun m q hq ↦
      iteratedFDerivWithin_congr (fun q' hq' ↦ ?_) (hKS hq) k
    have hz := hΛ (mem_prod.1 hq').1
    change inTangentCoordinates I I id id (fun y ↦ ((D.polygonData 1 ![a, b] (dseq m)).complexStructure
        (affineRead (levelGauge (dseq m) d' (cs m)) q'.1)).toEndomorphism y) x _ =
      inTangentCoordinates I I id id
        (fun y ↦ ((D.polygonData 1 ![a, b] d').complexStructure q'.1).toEndomorphism y) x _
    congr 1
    funext y
    rw [hP, hP, polygonData_endomorphism, polygonData_endomorphism,
      unaryTime_affineRead_levelGauge _ _ _ hz]

variable (D J) in
/-- The literal external-end clause for a fixed explicit witness. Keeping the
witness as a parameter permits the output-root assignment to be preserved. -/
def CanonicalExternalEnds {X : Fin 2 → O}
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))}
    (u : ℕ → D.Configurations X x z) (bb : ParametrizedBuilding D J)
    (r : Fin (bb.val.edges + 1) → ℕ → SphereAutomorphism)
    (external : Fin 2 → Fin (bb.val.edges + 1) × ℕ) : Prop :=
  Function.Injective external ∧
    (∀ i, ((bb.val.component (external i).1).ends D J)[(external i).2]? =
      some (D.endPaths X x z i)) ∧
    (∀ v i chord, ((bb.val.component v).ends D J)[i]? = some chord →
      (∀ e k l, bb.val.link e = .breaking k l →
        ¬ (bb.val.parent e = v ∧ k = i) ∧ ¬ (e.succ = v ∧ l = i)) →
      ∃ j, external j = (v, i)) ∧
    ∀ i q, (bb.val.component (external i).1).endPoint D J (external i).2 = some q →
      Tendsto (fun m ↦ (r (external i).1 m).symm
        ((u m).val.1.puncture i : OnePoint ℂ)) atTop (𝓝 q)

/-- The same disc-building gauges have an explicit complete external-end
witness `i ↦ (0, i.val)`. In particular the external output is exactly root
vertex zero, end zero. This uses full original chord paths and exact unary
puncture identities; neither target convergence nor a limit producer is an
input. The only link is the supplied node. -/
theorem canonicalExternalEnds_discBuilding
    {X : Fin 2 → O}
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))}
    (u : ℕ → D.Configurations X x z) {d' : PolygonDomain 1}
    {w : FilledPolygon (D.expand 1 X d') (L ∘ FloerGeometry.sideLabels X) (D.endPaths X x z)}
    {l : O} {δ : HolomorphicDisc I (L l) (J l)}
    {comp : Fin 2 → BuildingComponent D J} {parent : Fin 1 → Fin 2} {link : Fin 1 → BuildingLink}
    (hcomp0 : comp 0 = .main 1 X x z d' w) (hcomp1 : comp 1 = .disc l δ)
    {p q : OnePoint ℂ} (_hlink : link 0 = .node p q)
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J)
    (c σ ε : ℕ → ℝ) (t₀ : ℝ) :
    CanonicalExternalEnds D J u ⟨⟨1, comp, parent, link⟩, hvalid⟩
      (discBuildingGauges u d' c σ t₀ ε) (fun i ↦ (0, i.val)) ∧
      (fun i : Fin 2 ↦ ((0 : Fin 2), i.val)) 0 = (0, 0) := by
  refine ⟨?_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ h
    exact Fin.ext (congrArg Prod.snd h)
  · intro i
    change ((comp 0).ends D J)[i.val]? = some (D.endPaths X x z i)
    rw [hcomp0]
    change (List.ofFn (D.endPaths X x z))[i.val]? = _
    fin_cases i <;> rfl
  · refine Fin.forall_fin_two.2 ⟨fun k chord hch _ ↦ ?_, fun k chord hch _ ↦ ?_⟩
    · change ((comp 0).ends D J)[k]? = some chord at hch
      rw [hcomp0] at hch
      change (List.ofFn (D.endPaths X x z))[k]? = some chord at hch
      obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.1 hch
      rw [List.length_ofFn] at hk
      exact ⟨⟨k, hk⟩, rfl⟩
    · change ((comp 1).ends D J)[k]? = some chord at hch
      rw [hcomp1] at hch
      change ([] : List C(ChordInterval, M))[k]? = some chord at hch
      simp at hch
  · intro i q hq
    change (comp 0).endPoint D J i.val = some q at hq
    rw [hcomp0] at hq
    change (if h : i.val < 1 + 1 then some (d'.puncture ⟨i.val, h⟩ : OnePoint ℂ) else none) =
      some q at hq
    rw [dite_eq_left i.isLt, Option.some_inj, Fin.eta] at hq
    subst hq
    refine tendsto_const_nhds.congr fun m ↦ ?_
    exact (levelGauge_symm_puncture _ _ _ i).symm

end JainFirst.Unconditional.NativeTrineCriticalNativeLimit
