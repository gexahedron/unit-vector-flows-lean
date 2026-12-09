module

public import JainFirst.Unconditional.Extraction.StripChain
public import JainFirst.Unconditional.Extraction.StripGauge
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.UnaryStripPerturbations

/-!
# Gate 3, package G3-E1d: native convergence to a chain of broken strips

`parametrizedConverges_stripChain` reduces the full native convergence
`NativeInterface.V2.ParametrizedConverges` of a sequence of unary configurations to the chain
building `stripChainBuilding` (G3-E1c) to three analytic inputs, with the explicit gauges
`levelGauge (u m).domain (v i).domain (c i m)` (G3-E1b):

* `hmap`: for each level, `AllChartMapConverges` of the original maps after its gauge (smooth
  convergence in every sphere chart on the punctured disc of the level);
* `henergy`: convergence of the energies to the sum of the level energies;
* `hclass`: eventual equality of the normalized class with the sum of the level classes.

Every other clause is proved here for the literal objects: domain containment, the affine
smooth clause (from `hmap` at the identity chart), node clauses (there are no nodes),
collapse of the relative gauges across every chord break (from `hsep`: consecutive centres
separate), the external ends with exact puncture convergence, the side labels, and the
equation clause (exact invariance of the unary strip data under the gauges, from the named
fact `UnaryStripData D a b` of the selected family).

This is an intermediate result: `hmap`, `henergy` and `hclass` are the open analytic and
topological inputs (see `research/agents/gate3/STATE.md`, gate3b section).
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer JainFirst.Floer.UnaryStrip
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)

/-- Named fact of the selected (block-seed) family: the unary polygon data on every marked
domain are the explicit strip data of the pair `(a, b)`. It follows from
`unaryMarkedData D ![a,b] d = ⟨UnaryStrip.polygonData (D.pairData a b) d, _⟩`
(`blockSeedParameterGeometry_unaryMarkedData`, `blockSeedPullbackGeometry_unaryMarkedData`). -/
def UnaryStripData (a b : O) : Prop :=
  ∀ d : PolygonDomain 1, D.polygonData 1 ![a, b] d = UnaryStrip.polygonData (D.pairData a b) d

/-- A sequence converging uniformly because it is eventually equal to its limit. -/
theorem tendstoUniformlyOn_of_eqOn {ι α β : Type*} [UniformSpace β] {F : ι → α → β}
    {f : α → β} {p : Filter ι} {s : Set α} (h : ∀ n, EqOn (F n) f s) :
    TendstoUniformlyOn F f p s := by
  intro U hU
  exact Eventually.of_forall fun n x hx ↦ by rw [h n hx]; exact refl_mem_uniformity hU

omit [IsManifold I ∞ M] in
/-- The affine smooth clause of a component follows from its all-chart clause at the identity
chart, when the gauges send the component locus to finite points. -/
theorem affine_of_allChartMapConverges {f : ℕ → ℂ → M} {g : ℂ → M}
    {r : ℕ → SphereAutomorphism} {A : Set ℂ}
    (hr : ∀ m, ∀ z ∈ A, r m (z : OnePoint ℂ) = ((affineRead (r m) z : ℂ) : OnePoint ℂ))
    (h : AllChartMapConverges (I := I) (fun m w ↦ w.elim (f m 0) (f m)) (fun w ↦ w.elim (g 0) g)
      r ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' A))
    (K : Set ℂ) (hK : IsCompact K) (hKA : K ⊆ A) (y : M)
    (hy : ∀ w ∈ K, g w ∈ (extChartAt I y).source) (k : ℕ) :
    TendstoUniformlyOn
      (fun m ↦ iteratedFDerivWithin ℝ k
        (fun w : ℂ ↦ extChartAt I y (f m (((r m) (w : OnePoint ℂ)).elim 0 id))) A)
      (iteratedFDerivWithin ℝ k (fun w : ℂ ↦ extChartAt I y (g w)) A) atTop K := by
  have hσ := h (Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞) K hK (fun w hw ↦ ⟨w, hKA hw, rfl⟩) y hy k
  have hS : {w : ℂ | (Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞) (w : OnePoint ℂ) ∈
      (fun z : ℂ ↦ (z : OnePoint ℂ)) '' A} = A := by
    ext w
    simp only [Diffeomorph.coe_refl, id, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨z, hz, he⟩
      rwa [← OnePoint.coe_injective he]
    · exact fun hw ↦ ⟨w, hw, rfl⟩
  dsimp only at hσ
  rw [hS] at hσ
  refine hσ.congr (Eventually.of_forall fun m w hw ↦ ?_)
  refine iteratedFDerivWithin_congr (fun z hz ↦ ?_) (hKA hw) k
  simp only [Diffeomorph.coe_refl, id]
  rw [hr m z hz]
  rfl

variable {D J} {a b : O}

theorem buildingLocus_stripChain (hU : UnaryComponentStable D J) {N : ℕ}
    (y : Fin (N + 2) → D.Generators a b) (v : ChainLevels D y) (i : Fin (N + 1)) :
    buildingLocus D J (stripChainBuilding D J hU y v) i =
      (fun z : ℂ ↦ (z : OnePoint ℂ)) '' (v i).val.1.surface := by
  ext w
  constructor
  · exact fun h ↦ h.1
  · refine fun h ↦ ⟨h, fun e p q hl ↦ ?_⟩
    cases hl

theorem smoothBuildingLocus_stripChain (hU : UnaryComponentStable D J) {N : ℕ}
    (y : Fin (N + 2) → D.Generators a b) (v : ChainLevels D y) (i : Fin (N + 1)) :
    smoothBuildingLocus D J (stripChainBuilding D J hU y v) i = (v i).val.1.surface := by
  ext z
  constructor
  · rintro ⟨⟨z', hz', he⟩, -⟩
    rwa [← OnePoint.coe_injective he]
  · refine fun h ↦ ⟨⟨z, h, rfl⟩, fun e p q hl ↦ ?_⟩
    cases hl

/-- The gauges send the punctured disc of a level to finite points. -/
theorem levelGauge_coe_eq_affineRead (d d' : PolygonDomain 1) (c : ℝ) {z : ℂ}
    (hz : z ∈ d'.surface) :
    levelGauge d d' c (z : OnePoint ℂ) = ((affineRead (levelGauge d d' c) z : ℂ) : OnePoint ℂ) :=
  (coe_affineRead_levelGauge d d' c hz).symm

/-- Exact invariance of the unary strip data under the gauges: the equation clause holds for
a constant sequence. -/
theorem equationConverges_levelGauge (hP : UnaryStripData D a b)
    (dseq : ℕ → PolygonDomain 1) (d' : PolygonDomain 1) (cs : ℕ → ℝ) :
    EquationConverges (I := I)
      (fun m ↦ NativeInterface.oneForm (D.polygonData 1 ![a, b] (dseq m)))
      (fun m w ↦ ((D.polygonData 1 ![a, b] (dseq m)).complexStructure w).toEndomorphism)
      (fun z w x ↦ NativeInterface.oneForm (D.polygonData 1 ![a, b] d') z w x)
      (fun w ↦ ((D.polygonData 1 ![a, b] d').complexStructure w).toEndomorphism)
      (fun m ↦ levelGauge (dseq m) d' (cs m)) d'.surface := by
  intro x K _ hKS k
  refine ⟨fun w _ ↦ ?_, ?_⟩
  · dsimp only
    refine tendstoUniformlyOn_of_eqOn fun m q hq ↦
      iteratedFDerivWithin_congr (fun q' hq' ↦ ?_) (hKS hq) k
    have hz := (mem_prod.1 hq').1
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
    have hz := (mem_prod.1 hq').1
    change inTangentCoordinates I I id id (fun y ↦ ((D.polygonData 1 ![a, b] (dseq m)).complexStructure
        (affineRead (levelGauge (dseq m) d' (cs m)) q'.1)).toEndomorphism y) x _ =
      inTangentCoordinates I I id id
        (fun y ↦ ((D.polygonData 1 ![a, b] d').complexStructure q'.1).toEndomorphism y) x _
    congr 1
    funext y
    rw [hP, hP, polygonData_endomorphism, polygonData_endomorphism,
      unaryTime_affineRead_levelGauge _ _ _ hz]

/-- The external punctures converge exactly: each gauge sends the puncture of the sequence to
the same puncture of its level. -/
theorem tendsto_levelGauge_symm_puncture {N : ℕ} (y : Fin (N + 2) → D.Generators a b)
    (v : ChainLevels D y) (dseq : ℕ → PolygonDomain 1) (c : Fin (N + 1) → ℕ → ℝ)
    (w : Fin (N + 1)) (k : Fin 2) {q : OnePoint ℂ}
    (hq : ((stripChainData D J y v).component w).endPoint D J k.val = some q) :
    Tendsto (fun m ↦ (levelGauge (dseq m) (v w).val.1 (c w m)).symm
      ((dseq m).puncture k : OnePoint ℂ)) atTop (𝓝 q) := by
  rw [stripChain_endPoint, dite_eq_left k.isLt, Option.some_inj] at hq
  subst hq
  refine tendsto_const_nhds.congr fun m ↦ ?_
  exact (levelGauge_symm_puncture _ _ _ k).symm

/-- **G3-E1d (reduction to the analytic inputs).** A sequence of unary configurations from the
input `y (N+1)` to the output `y 0` converges natively to the chain building of the levels `v`,
with the explicit level gauges, as soon as (i) consecutive centres separate, (ii) each level
converges smoothly in every sphere chart after its gauge, (iii) energies converge to the sum of
the level energies and (iv) the class is eventually the sum of the level classes. -/
theorem parametrizedConverges_stripChain (hP : UnaryStripData D a b)
    (hU : UnaryComponentStable D J) {N : ℕ} (y : Fin (N + 2) → D.Generators a b)
    (v : ChainLevels D y)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0))
    (c : Fin (N + 1) → ℕ → ℝ)
    (hsep : ∀ e : Fin N, Tendsto (fun m ↦ c e.succ m - c e.castSucc m) atTop atTop)
    (hmap : ∀ i, AllChartMapConverges (I := I)
      (fun m w ↦ w.elim ((u m).val.2.solution.toFun 0) (u m).val.2.solution.toFun)
      ((configComponent D J (v i)).map D J)
      (fun m ↦ levelGauge (u m).val.1 (v i).val.1 (c i m))
      ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' (v i).val.1.surface))
    (henergy : Tendsto (fun m ↦ (u m).val.2.solution.energy) atTop
      (𝓝 (∑ i, (v i).val.2.solution.energy)))
    (hclass : ∀ᶠ m in atTop,
      D.configurationClass ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0) (u m) =
        ∑ i, D.configurationClass ![a, b] (unaryInputs D a b (y i.succ)) (y i.castSucc) (v i)) :
    ParametrizedConverges D J ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0) u
      (stripChainBuilding D J hU y v) := by
  refine ⟨fun i m ↦ levelGauge (u m).val.1 (v i).val.1 (c i m), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro i
    rw [buildingLocus_stripChain]
    exact hmap i
  · intro i K _ hK
    rw [buildingLocus_stripChain] at hK
    exact Eventually.of_forall fun m ↦ (levelGauge_mapsTo_surface _ _ _).mono_left hK
  · intro i K hK hKS _ y' hy k
    rw [smoothBuildingLocus_stripChain] at hKS ⊢
    exact affine_of_allChartMapConverges (f := fun m ↦ (u m).val.2.solution.toFun)
      (g := (v i).val.2.solution.toFun)
      (fun m z hz ↦ levelGauge_coe_eq_affineRead _ _ _ hz) (hmap i) K hK hKS y' hy k
  · intro e p q hl
    cases hl
  · intro i K _ hK
    rw [smoothBuildingLocus_stripChain] at hK
    exact Eventually.of_forall fun m w hw ↦ levelGauge_mapsTo_surface _ _ _ ⟨w, hK hw, rfl⟩
  · intro e i j hl
    cases hl
    refine ⟨((v e.castSucc).val.1.puncture 1 : OnePoint ℂ),
      ((v e.succ).val.1.puncture 0 : OnePoint ℂ), rfl, rfl, ?_, ?_⟩
    · exact collapses_levelGauge_atTop (fun m ↦ (u m).val.1) (v e.castSucc).val.1
        (v e.succ).val.1 (hsep e)
    · refine collapses_levelGauge_atBot (fun m ↦ (u m).val.1) (v e.succ).val.1
        (v e.castSucc).val.1 ((tendsto_neg_atTop_atBot.comp (hsep e)).congr fun m ↦ ?_)
      simp only [Function.comp_apply, neg_sub]
      rfl
  · refine ⟨![((0 : Fin (N + 1)), 0), (Fin.last N, 1)], ?_, ?_, ?_, ?_, rfl⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i
      · change ([(y (0 : Fin (N + 1)).castSucc).val, (y (0 : Fin (N + 1)).succ).val] :
          List C(ChordInterval, M))[0]? = some (y 0).val
        rw [Fin.castSucc_zero]
        rfl
      · change ([(y (Fin.last N).castSucc).val, (y (Fin.last N).succ).val] :
          List C(ChordInterval, M))[1]? = some (y (Fin.last (N + 1))).val
        rw [Fin.succ_last]
        rfl
    · intro w i chord hch hfree
      rw [show ((stripChainBuilding D J hU y v).val.component w).ends D J =
        [(y w.castSucc).val, (y w.succ).val] from rfl] at hch
      rcases i with _ | _ | i
      · rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨e, rfl⟩
        · exact ⟨0, rfl⟩
        · exact absurd ⟨rfl, rfl⟩ (hfree e 1 0 rfl).2
      · rcases Fin.eq_castSucc_or_eq_last w with ⟨e, rfl⟩ | rfl
        · exact absurd ⟨rfl, rfl⟩ (hfree e 1 0 rfl).1
        · exact ⟨1, rfl⟩
      · simp at hch
    · intro i q hq
      have hk : (![((0 : Fin (N + 1)), 0), (Fin.last N, 1)] i).2 = i.val := by
        fin_cases i <;> rfl
      rw [hk] at hq
      exact tendsto_levelGauge_symm_puncture (J := J) y v (fun m ↦ (u m).val.1) c _ i hq
  · intro i a' K _ hKS hside
    rw [smoothBuildingLocus_stripChain] at hKS
    refine Eventually.of_forall fun m w hw ↦ ?_
    obtain ⟨z, ⟨j, hj, hzj⟩, hzw⟩ := hside w hw
    obtain rfl : z = w := OnePoint.coe_injective hzw
    exact ⟨j, hj, affineRead_levelGauge_side _ _ _ hzj⟩
  · intro i
    rw [smoothBuildingLocus_stripChain]
    exact equationConverges_levelGauge hP (fun m ↦ (u m).val.1) (v i).val.1 (c i)
  · rw [stripChainBuilding_energy]
    exact henergy
  · rw [stripChainBuilding_class]
    exact hclass

end JainFirst.Unconditional.Extraction
