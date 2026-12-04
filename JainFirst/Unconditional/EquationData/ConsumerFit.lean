module

public import JainFirst.Unconditional.EquationData.Main
public import JainFirst.Unconditional.OrdinaryStage.RoundBoundary
public import JainFirst.Unconditional.Extraction.StripChainConvergence
public import JainFirst.Unconditional.Extraction.SmallEnergy.EquationStructureConvergence
public import JainFirst.Unconditional.Extraction.SmallEnergy.StripSmallEnergy

/-!
# Consumer fit of `equation-convergence--physical-data`

Three compiled applications of `principalWindowDataConverges` and `stripReadingDataConverges` to
the real consumers, for an arbitrary member `P` of the class and an arbitrary stage `s`:

* `memberChartStructureConverges`: the theorem discharges the hypothesis `hEq` of
  `equationConverges_almostComplexInChartAt` (`SmallEnergy/EquationStructureConvergence.lean:85`),
  whose conclusion is the all-order chart structure convergence used by the local estimates.
* `principalVertex_equationConverges`: it discharges the clause `EquationConverges` of
  `NativeInterface.V2.ParametrizedConverges` (`Boundary.lean:396`) at every principal unary
  vertex `.main 1 ![a, b] _ _ d' _` of every building, with the level gauges as the vertex gauges,
  for every native geometry whose unary data are those of `P.data s` (the named fact
  `UnaryStripData D a b` of `StripChainConvergence.lean:55` and `D.pairData a b = P.data s`). The
  locus is the actual `smoothBuildingLocus`, which may miss node flags.
* `memberStripSmallEnergy`: the two strip readings and the proved `roundBoundaryData` discharge the
  data hypotheses `hends`, `hlow`, `hupp` of `exists_uniform_smallEnergy_strip`
  (`SmallEnergy/StripSmallEnergy.lean:336`) for the constant family of `P.data s`; the geometric
  hypotheses on the ambient embedding, `J₀` and the two branes stay with that consumer.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.EquationData

open JainFirst.Floer JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
  {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : JainFirst.Analysis.HilbertParameters}

local notation "Mₛ" => Dart E → UnitSphere
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "Eₛ" => Dart E → EuclideanSpace ℝ (Fin 2)

/-- **Fit 1.** The member statement discharges the hypothesis of
`equationConverges_almostComplexInChartAt`: all-order chart structure convergence of the same
datum on every principal window, in every target chart. -/
theorem memberChartStructureConverges (P : OrdinaryStageFamily G φ a F aL) (s : Finset E)
    (dseq : ℕ → PolygonDomain 1) (d' : PolygonDomain 1) (cs : ℕ → ℝ) (α : Mₛ)
    (K : Set ((ℝ × ℝ) × Eₛ)) (hK : IsCompact K)
    (hKS : K ⊆ realToComplexChartEquiv Eₛ ⁻¹' (d'.surface ×ˢ (extChartAt Iₛ α).target)) (k : ℕ) :
    let S := realToComplexChartEquiv Eₛ ⁻¹' (d'.surface ×ˢ (extChartAt Iₛ α).target)
    TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ k
      (TauCeti.Floer.almostComplexInChartAt Iₛ α (fun w x ↦
        SmoothAlmostComplexStructure.almostComplexStructureAt
          ((UnaryStrip.polygonData (P.data s) (dseq m)).complexStructure
            (((levelGauge (dseq m) d' (cs m))
              ((Complex.equivRealProdCLM.symm w : ℂ) : OnePoint ℂ)).elim 0 id)) x)) S)
      (iteratedFDerivWithin ℝ k (TauCeti.Floer.almostComplexInChartAt Iₛ α
        (fun w x ↦ ((UnaryStrip.polygonData (P.data s) d').complexStructure
          (Complex.equivRealProdCLM.symm w)).almostComplexStructureAt x)) S)
      atTop K :=
  equationConverges_almostComplexInChartAt
    (sourceJ := fun m ↦ (UnaryStrip.polygonData (P.data s) (dseq m)).complexStructure)
    (targetJ := (UnaryStrip.polygonData (P.data s) d').complexStructure)
    (principalWindowDataConverges G φ a F aL P s dseq d' cs d'.surface subset_rfl)
    d'.uniqueDiffOn_surface α K hK hKS k

omit [DecidableEq E] in
/-- The smooth locus of a principal unary vertex lies in the punctured disc of its domain. -/
theorem smoothBuildingLocus_subset_surface {O : Type} {L : O → Set Mₛ}
    {D : NativeInterface.Geometry (form := σ) L} {J : O → SmoothAlmostComplexStructure Iₛ Mₛ}
    {b : ParametrizedBuilding D J} {v : Fin (b.val.edges + 1)} {n : ℕ} {X : Fin (n + 1) → O}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))} {d' : PolygonDomain n}
    {w : Floer.FilledPolygon (D.expand n X d') (L ∘ FloerGeometry.sideLabels X) (D.endPaths X x z)}
    (hv : b.val.component v = .main n X x z d' w) :
    smoothBuildingLocus D J b v ⊆ d'.surface := by
  intro q hq
  have h := hq.1
  rw [hv] at h
  obtain ⟨q', hq', he⟩ := h
  rwa [← OnePoint.coe_injective he]

/-- **Fit 2.** The clause `EquationConverges` of `ParametrizedConverges` at a principal unary
vertex, with the level gauges as vertex gauges, for any native geometry whose unary data are those
of the same stage datum `P.data s`. -/
theorem principalVertex_equationConverges (P : OrdinaryStageFamily G φ a F aL) (s : Finset E)
    {O : Type} {L : O → Set Mₛ} (D : NativeInterface.Geometry (form := σ) L)
    (J : O → SmoothAlmostComplexStructure Iₛ Mₛ) {l₀ l₁ : O} (hP : UnaryStripData D l₀ l₁)
    (hpair : D.pairData l₀ l₁ = P.data s)
    {x : ∀ i : Fin 1,
      D.Generators ((![l₀, l₁] : Fin 2 → O) i.castSucc) ((![l₀, l₁] : Fin 2 → O) i.succ)}
    {z : D.Generators ((![l₀, l₁] : Fin 2 → O) 0) ((![l₀, l₁] : Fin 2 → O) (Fin.last 1))}
    (u : ℕ → D.Configurations ![l₀, l₁] x z) (bb : ParametrizedBuilding D J)
    (v : Fin (bb.val.edges + 1)) (d' : PolygonDomain 1)
    (hv : ∃ (x' : ∀ i : Fin 1, D.Generators ((![l₀, l₁] : Fin 2 → O) i.castSucc)
        ((![l₀, l₁] : Fin 2 → O) i.succ))
      (z' : D.Generators ((![l₀, l₁] : Fin 2 → O) 0) ((![l₀, l₁] : Fin 2 → O) (Fin.last 1)))
      (w : Floer.FilledPolygon (D.expand 1 ![l₀, l₁] d')
        (L ∘ FloerGeometry.sideLabels ![l₀, l₁]) (D.endPaths ![l₀, l₁] x' z')),
      bb.val.component v = .main 1 ![l₀, l₁] x' z' d' w)
    (cs : ℕ → ℝ) :
    EquationConverges (I := Iₛ)
      (fun m ↦ NativeInterface.oneForm (D.polygonData 1 ![l₀, l₁] (u m).val.1))
      (fun m w ↦ ((D.polygonData 1 ![l₀, l₁] (u m).val.1).complexStructure w).toEndomorphism)
      ((bb.val.component v).oneForm D J)
      (fun w ↦ (bb.val.component v).structure D J (w : OnePoint ℂ))
      (fun m ↦ levelGauge (u m).val.1 d' (cs m))
      (smoothBuildingLocus D J bb v) := by
  obtain ⟨x', z', w, hv⟩ := hv
  have hdata : ∀ d : PolygonDomain 1,
      D.polygonData 1 ![l₀, l₁] d = UnaryStrip.polygonData (P.data s) d := fun d ↦ by
    rw [hP d, hpair]
  have hsrc : (fun m ↦ NativeInterface.oneForm (D.polygonData 1 ![l₀, l₁] (u m).val.1)) =
      fun m ↦ NativeInterface.oneForm (UnaryStrip.polygonData (P.data s) (u m).val.1) := by
    funext m
    rw [hdata]
  have hsrcJ : (fun m (w : ℂ) (y : Mₛ) ↦ ((D.polygonData 1 ![l₀, l₁] (u m).val.1).complexStructure
      w).toEndomorphism y) = fun m w y ↦
        ((UnaryStrip.polygonData (P.data s) (u m).val.1).complexStructure w).toEndomorphism y := by
    funext m w
    rw [hdata]
  have htgt : (bb.val.component v).oneForm D J =
      NativeInterface.oneForm (UnaryStrip.polygonData (P.data s) d') := by
    rw [hv, ← hdata]
    rfl
  have htgtJ : (fun w : ℂ ↦ (bb.val.component v).structure D J (w : OnePoint ℂ)) =
      fun w y ↦ ((UnaryStrip.polygonData (P.data s) d').complexStructure w).toEndomorphism y := by
    rw [hv, ← hdata]
    rfl
  rw [hsrc, hsrcJ, htgt, htgtJ]
  exact principalWindowDataConverges G φ a F aL P s (fun m ↦ (u m).val.1) d' cs _
    (smoothBuildingLocus_subset_surface hv)

/-- **Fit 3.** The two strip readings and the proved round boundary values discharge the data
hypotheses of the uniform closed-strip small-energy estimate for the constant family of the same
datum `P.data s`. The remaining hypotheses (ambient embedding, tame `J₀`, Lagrangian branes) are
those of the consumer. -/
theorem memberStripSmallEnergy (P : OrdinaryStageFamily G φ a F aL) (s : Finset E)
    {F₀ H₀ N₀ F₁ H₁ N₁ Y : Type*}
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀] [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless] [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
    [IsManifold I₀ (⊤ : ℕ∞) N₀] [CompactSpace N₀] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [FiniteDimensional ℝ F₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁}
    [I₁.Boundaryless] [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ (⊤ : ℕ∞) N₁]
    [CompactSpace N₁] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ι : Mₛ → Y} (hι : ContMDiff Iₛ 𝓘(ℝ, Y) 1 ι) (hιe : Topology.IsEmbedding ι)
    (hJ₀ : SmoothTwoForm.Tames σ (V4.potentialProductStructure (Dart E)))
    {i₀ : N₀ → Mₛ}
    (hL₀ : (sphereProductForm_isSymplectic (Dart E)).isNondegenerate.IsLagrangianEmbedding I₀ i₀)
    {i₁ : N₁ → Mₛ}
    (hL₁ : (sphereProductForm_isSymplectic (Dart E)).isNondegenerate.IsLagrangianEmbedding I₁ i₁) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ _p in 𝓝 (OnePoint.infty : OnePoint ℕ),
      ∀ (x y : Floer.HamiltonianChord (P.data s) (range i₀) (range i₁))
        (u : Floer.Strip (P.data s) x y)
        ⦃z : ℝ × ℝ⦄ ⦃r : ℝ⦄, z ∈ Floer.closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ y in Metric.ball z r ∩ Floer.closedStrip, Floer.stripDensity (P.data s) u.map y <
          δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ Floer.stripMap u.map) Floer.closedStrip z‖ ^ 2 ≤
          C * (r ^ 2 + ∫ y in Metric.ball z r ∩ Floer.closedStrip,
            Floer.stripDensity (P.data s) u.map y) ∧
        r ^ 2 * floerEnergyDensityWithin σ (fun _ _ ↦ 0)
            (fun w x ↦ (P.data s).hamiltonian (w.2, x))
            (Floer.stripMap u.map) Floer.closedStrip z ≤
          C * (r ^ 2 + ∫ y in Metric.ball z r ∩ Floer.closedStrip,
            Floer.stripDensity (P.data s) u.map y) :=
  exists_uniform_smallEnergy_strip (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
    hι hιe hJ₀ hL₀ hL₁ (P := fun _ ↦ P.data s)
    (fun _ x ↦ ⟨roundBoundaryData G φ a F aL P s 0 (Or.inl rfl) x,
      roundBoundaryData G φ a F aL P s 1 (Or.inr rfl) x⟩)
    (stripReadingDataConverges G φ a F aL P s _).1
    (stripReadingDataConverges G φ a F aL P s _).2

end JainFirst.Unconditional.EquationData
