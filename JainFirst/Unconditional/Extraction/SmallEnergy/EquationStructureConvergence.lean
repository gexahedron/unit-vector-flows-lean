module

public import JainFirst.NativeInterface.V2.Boundary
public import JainFirst.Floer.V4.Coherence
public import JainFirst.Floer.SpatialJetOperations
public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryChartData
public import JainFirst.Unconditional.Extraction.SmallEnergy.NativeReparametrization
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.V4.StructureGaugeJetTransport
import JainFirst.Floer.PolygonCalculus
import JainFirst.Unconditional.Extraction.SmallEnergy.StripCharts
import JainFirst.Unconditional.Extraction.SmallEnergy.WindowJets

/-!
# Native equation convergence in small-energy charts

The native convergence of tangent endomorphisms gives compact-uniform convergence of the
structure jets used by the local estimates. Fixed source and adapted target charts preserve
this convergence on windows with unique within derivatives.
-/

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

@[expose] public noncomputable section

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

section WithinJets

variable {κ E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : Filter κ} {K : Set E} {T : Set F}

/-- Linear changes of input coordinates commute with every within derivative. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_comp_equiv (e : E ≃L[ℝ] F)
    {g : κ → F → G} {g₀ : F → G} (hT : UniqueDiffOn ℝ T) (hK : K ⊆ e ⁻¹' T) (r : ℕ)
    (h : TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r (g k) T)
      (iteratedFDerivWithin ℝ r g₀ T) l (e '' K)) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r (g k ∘ e) (e ⁻¹' T))
      (iteratedFDerivWithin ℝ r (g₀ ∘ e) (e ⁻¹' T)) l K := by
  let A := ContinuousMultilinearMap.compContinuousLinearMapL (F := G)
    (fun _ : Fin r ↦ e.toContinuousLinearMap)
  have hp := (h.comp e).mono (show K ⊆ e ⁻¹' (e '' K) from subset_preimage_image _ _)
  have hA := A.uniformContinuous.comp_tendstoUniformlyOn hp
  refine (hA.congr (.of_forall fun k x hx ↦ ?_)).congr_right (fun x hx ↦ ?_)
  · exact (e.iteratedFDerivWithin_comp_right (g k) hT (hK hx) r).symm
  · exact (e.iteratedFDerivWithin_comp_right g₀ hT (hK hx) r).symm

end WithinJets

section StructureCoordinates

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Change only the source coordinate, leaving the target chart fixed. -/
def realToComplexChartEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ((ℝ × ℝ) × E) ≃L[ℝ] (ℂ × E) :=
  Complex.equivRealProdCLM.symm.prodCongr (ContinuousLinearEquiv.refl ℝ E)

/-- The chart maps in the estimates are the bundle-coordinate endomorphisms in the native
equation convergence, after changing the source from `ℂ` to `ℝ × ℝ`. -/
theorem almostComplexInChartAt_eq_inTangentCoordinates (α : M)
    (J : ℂ → SmoothAlmostComplexStructure I M) :
    TauCeti.Floer.almostComplexInChartAt I α
      (fun z x ↦ (J (Complex.equivRealProdCLM.symm z)).almostComplexStructureAt x) =
    (fun q : ℂ × E ↦ inTangentCoordinates I I id id (J q.1).toEndomorphism
      α ((extChartAt I α).symm q.2)) ∘ realToComplexChartEquiv E := by
  funext q
  rcases q with ⟨z, y⟩
  ext1 v
  rw [TauCeti.Floer.almostComplexInChartAt_apply]
  simp only [realToComplexChartEquiv, Function.comp_apply, ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.refl_apply, inTangentCoordinates, id_eq, ContinuousLinearMap.inCoordinates,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  rfl

/-- The native equation hypothesis gives the actual chart structure convergence of every order
on compact subsets of its real-coordinate window. -/
theorem equationConverges_almostComplexInChartAt
    {source : ℕ → ℂ → ℂ → M → ℝ} {target : ℂ → ℂ → M → ℝ}
    {sourceJ : ℕ → ℂ → SmoothAlmostComplexStructure I M}
    {targetJ : ℂ → SmoothAlmostComplexStructure I M}
    {r : ℕ → JainFirst.Floer.SphereAutomorphism} {locus : Set ℂ}
    (hEq : NativeInterface.V2.EquationConverges source
      (fun m z x ↦ (sourceJ m z).toEndomorphism x) target
      (fun z x ↦ (targetJ z).toEndomorphism x) r locus)
    (hL : UniqueDiffOn ℝ locus) (α : M) (K : Set ((ℝ × ℝ) × E)) (hK : IsCompact K)
    (hKS : K ⊆ realToComplexChartEquiv E ⁻¹' (locus ×ˢ (extChartAt I α).target)) (k : ℕ) :
    let S := realToComplexChartEquiv E ⁻¹' (locus ×ˢ (extChartAt I α).target)
    TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ k
      (TauCeti.Floer.almostComplexInChartAt I α (fun u x ↦
        SmoothAlmostComplexStructure.almostComplexStructureAt
          (sourceJ m (((r m) ((Complex.equivRealProdCLM.symm u : ℂ) : OnePoint ℂ)).elim 0 id)) x)) S)
      (iteratedFDerivWithin ℝ k (TauCeti.Floer.almostComplexInChartAt I α
        (fun u x ↦ (targetJ (Complex.equivRealProdCLM.symm u)).almostComplexStructureAt x)) S)
      atTop K := by
  dsimp only
  have hsource (m : ℕ) := almostComplexInChartAt_eq_inTangentCoordinates α
    (fun z ↦ sourceJ m (((r m) (z : OnePoint ℂ)).elim 0 id))
  simp only [hsource, almostComplexInChartAt_eq_inTangentCoordinates α targetJ]
  have hImage : realToComplexChartEquiv E '' K ⊆ locus ×ˢ (extChartAt I α).target := by
    rintro _ ⟨q, hq, rfl⟩
    exact hKS hq
  exact tendstoUniformlyOn_iteratedFDerivWithin_comp_equiv (realToComplexChartEquiv E)
    (hL.prod (uniqueDiffOn_extChartAt_target α)) hKS k
    (hEq α _ (hK.image (realToComplexChartEquiv E).continuous) hImage k).2

variable {O : Type} {form : SmoothTwoForm I M} {L : O → Set M}

/-- Read the literal native structure of a reparametrized polygon in a fixed target chart. -/
theorem nativeChartStructure_inChartAt {n : ℕ} {d : JainFirst.Floer.PolygonDomain n}
    (P : JainFirst.Floer.PolygonData d form) (g : ℂ → ℂ) (α : M) (q : (ℝ × ℝ) × E) :
    TauCeti.Floer.almostComplexInChartAt I α (nativeChartStructure P g) q =
      inTangentCoordinates I I id id
        (P.complexStructure (g (Complex.equivRealProdCLM.symm q.1))).toEndomorphism
        α ((extChartAt I α).symm q.2) :=
  congrFun (almostComplexInChartAt_eq_inTangentCoordinates α (P.complexStructure ∘ g)) q

/-- The analytic chart coefficient for the structure pulled back to a polygon component is
the coefficient tested by the stable coherence condition. -/
theorem componentStructure_almostComplexInChartAt {n : ℕ}
    (D : JainFirst.Floer.FloerGeometry (form := form) L) (X : Fin (n + 2) → O)
    (d : JainFirst.Floer.PolygonDomain (n + 1)) (φ : JainFirst.Floer.DiscAutomorphism) (α : M) :
    TauCeti.Floer.almostComplexInChartAt I α (fun u x ↦
      SmoothAlmostComplexStructure.almostComplexStructureAt
        ((D.polygonData (n + 1) X d).complexStructure (φ.toFun (Complex.equivRealProdCLM.symm u))) x) =
    JainFirst.Floer.V4.componentStructure D X d φ α ∘ realToComplexChartEquiv E := by
  exact almostComplexInChartAt_eq_inTangentCoordinates α
    (fun z ↦ (D.polygonData (n + 1) X d).complexStructure (φ.toFun z))

omit [FiniteDimensional ℝ E] in
/-- Pulled-back structure coefficients are smooth within the limiting domain wherever their
source points avoid the moving punctures. -/
theorem componentStructure_contDiffWithinAt_of_mem {n m : ℕ}
    (D : JainFirst.Floer.FloerGeometry (form := form) L) (X : Fin (n + 2) → O)
    (e : JainFirst.Floer.PolygonDomain (n + 1)) (d : JainFirst.Floer.PolygonDomain (m + 1))
    (f : JainFirst.Floer.DiscAutomorphism) (α : M) {q : ℂ × E}
    (hq : q ∈ d.surface ×ˢ (extChartAt I α).target) (hf : f.toFun q.1 ∈ e.surface) :
    ContDiffWithinAt ℝ ∞ (JainFirst.Floer.V4.componentStructure D X e f α)
      (d.surface ×ˢ (extChartAt I α).target) q :=
  JainFirst.Floer.V4.componentStructure_contDiffWithinAt_of_map D X e d f α hq hf

/-- Stable component convergence in coherence implies the structure-jet input of the local
estimates in each fixed target chart. This also applies to compacts meeting a labelled side. -/
theorem coherent_component_almostComplexInChartAt {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (D : JainFirst.Floer.FloerGeometry (form := form) L) (hD : JainFirst.Floer.V4.SeidelConsistency D)
    (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O) (ds : ℕ → JainFirst.Floer.PolygonDomain (n + 1))
    (d : JainFirst.Floer.PolygonDomain (m + 1)) (φ : ℕ → JainFirst.Floer.DiscAutomorphism)
    (π : Fin (n + 2) → Fin (m + 2)) (hφ : JainFirst.Floer.V4.ComponentLimit X Y ds d φ π)
    (α : M) (K : Set ((ℝ × ℝ) × E)) (hK : IsCompact K)
    (hKS : K ⊆ realToComplexChartEquiv E ⁻¹' (d.surface ×ˢ (extChartAt I α).target)) (k : ℕ) :
    let S := realToComplexChartEquiv E ⁻¹' (d.surface ×ˢ (extChartAt I α).target)
    TendstoUniformlyOn (fun i ↦ iteratedFDerivWithin ℝ k
      (TauCeti.Floer.almostComplexInChartAt I α (fun u x ↦
        ((D.polygonData (n + 1) X (ds i)).complexStructure
          ((φ i).toFun (Complex.equivRealProdCLM.symm u))).almostComplexStructureAt x)) S)
      (iteratedFDerivWithin ℝ k (TauCeti.Floer.almostComplexInChartAt I α (fun u x ↦
        SmoothAlmostComplexStructure.almostComplexStructureAt
          ((D.polygonData (m + 1) Y d).complexStructure
            (JainFirst.Floer.DiscAutomorphism.refl.toFun (Complex.equivRealProdCLM.symm u))) x)) S)
      atTop K := by
  dsimp only
  simp only [componentStructure_almostComplexInChartAt]
  have hImage : realToComplexChartEquiv E '' K ⊆ d.surface ×ˢ (extChartAt I α).target := by
    rintro _ ⟨q, hq, rfl⟩
    exact hKS hq
  exact tendstoUniformlyOn_iteratedFDerivWithin_comp_equiv (realToComplexChartEquiv E)
    (d.uniqueDiffOn_surface.prod (uniqueDiffOn_extChartAt_target α)) hKS k
    ((hD.2 n m hn hm X Y ds d φ π hφ).2 α _
      (hK.image (realToComplexChartEquiv E).continuous) hImage k).2

end StructureCoordinates

section FixedAdaptedChart

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative conjugation by a fixed adapted chart preserves all within-structure jets,
also on one-sided windows. Only the image of the compact window is used to test convergence. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_transportStructure
    {S : OpenPartialHomeomorph G E} (hS : ContDiffOn ℝ ∞ S S.source)
    (hSs : ContDiffOn ℝ ∞ S.symm S.target) {W : Set (ℂ × E)} {V K : Set (ℂ × G)}
    (hW : UniqueDiffOn ℝ W) (hV : UniqueDiffOn ℝ V) (hVW : V ⊆ transportDomain S W)
    (hK : IsCompact K) (hKV : K ⊆ V)
    {J : ℕ → ℂ × E → E →L[ℝ] E} {J₀ : ℂ × E → E →L[ℝ] E}
    (hJ₀ : ContDiffOn ℝ ∞ J₀ W)
    (hJ : ∀ᶠ k in atTop, ∀ y ∈ (fun q : ℂ × G ↦ (q.1, S q.2)) '' K,
      ContDiffWithinAt ℝ ∞ (J k) W y)
    (hJet : ∀ j : ℕ, TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ j (J k) W)
      (iteratedFDerivWithin ℝ j J₀ W) atTop ((fun q : ℂ × G ↦ (q.1, S q.2)) '' K)) (r : ℕ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r (transportStructure S (J k)) V)
      (iteratedFDerivWithin ℝ r (transportStructure S J₀) V) atTop K := by
  let f (q : ℂ × G) : ℂ × E := (q.1, S q.2)
  let A (q : ℂ × G) := fderiv ℝ S.symm (S q.2)
  let B (q : ℂ × G) := fderiv ℝ S q.2
  have hVsource : V ⊆ {q : ℂ × G | q.2 ∈ S.source} := fun _ hq ↦ (hVW hq).1
  have hf : ContDiffOn ℝ ∞ f V := contDiffOn_infty.mpr fun _ ↦
    (contDiffOn_transport_maps hS hSs).1.mono hVsource
  have hA : ContDiffOn ℝ ∞ A V := contDiffOn_infty.mpr fun _ ↦
    (contDiffOn_transport_maps hS hSs).2.1.mono hVsource
  have hB : ContDiffOn ℝ ∞ B V := contDiffOn_infty.mpr fun _ ↦
    (contDiffOn_transport_maps hS hSs).2.2.mono hVsource
  have hfW : MapsTo f V W := fun _ hq ↦ (hVW hq).2
  have hcomp := tendstoUniformlyOn_iteratedFDerivWithin_fixed_pullback
    hV hW hK hKV hf hfW hJ₀ hJ hJet
  have hC₀ : ContDiffOn ℝ ∞ (J₀ ∘ f) V := hJ₀.comp hf hfW
  have hC : ∀ᶠ k in atTop, ∀ x ∈ K, ContDiffWithinAt ℝ ∞ (J k ∘ f) V x :=
    hJ.mono fun _ hk x hx ↦ (hk _ ⟨x, hx, rfl⟩).comp x (hf x (hKV hx)) hfW
  let g (a : (E →L[ℝ] G) × ((E →L[ℝ] E) × (G →L[ℝ] E))) := a.1.comp (a.2.1.comp a.2.2)
  have hg : ContDiff ℝ ∞ g :=
    contDiff_fst.clm_comp ((contDiff_fst.comp contDiff_snd).clm_comp
      (contDiff_snd.comp contDiff_snd))
  have hCB (j : ℕ) := JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_prodMk hV hKV hC₀ hB
    (hC.mono fun _ hk x hx ↦ ⟨hk x hx, hB x (hKV hx)⟩) hcomp
    (fun k ↦ tendstoUniformlyOn_const_self _ (iteratedFDerivWithin ℝ k B V) K) j
  have hACB (j : ℕ) := JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_prodMk hV hKV
    hA (hC₀.prodMk hB)
    (hC.mono fun _ hk x hx ↦ ⟨hA x (hKV hx), (hk x hx).prodMk (hB x (hKV hx))⟩)
    (fun k ↦ tendstoUniformlyOn_const_self _ (iteratedFDerivWithin ℝ k A V) K) hCB j
  exact JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_comp_fixed hV hK hKV
    isOpen_univ hg.contDiffOn (hA.prodMk (hC₀.prodMk hB)) (mapsTo_univ _ _)
    (.of_forall fun _ ↦ mapsTo_univ _ _)
    (hC.mono fun _ hk x hx ↦ (hA x (hKV hx)).prodMk ((hk x hx).prodMk (hB x (hKV hx))))
    hACB r

end FixedAdaptedChart

end JainFirst.Unconditional.Extraction.SmallEnergy
