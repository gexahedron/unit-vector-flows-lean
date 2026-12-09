module

public import JainFirst.Unconditional.ContinuationEndpointCompactness.SignedFibre
public import JainFirst.Floer.CompactStripShift
import all JainFirst.Floer.StripDomain
import all JainFirst.Unconditional.ContinuationEndWindowPassage.ZeroLimit

/-! Attach the completed autonomous strip, with both of its full original
chords, to the actual convergent window. Neither the limit nor its canonical
jets change when it is read back as the rigid native quotient point. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndpointCompactness

open JainFirst.Floer JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.StripCompactness JainFirst.Unconditional.ContinuationEndWindowPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {lo hi K : Set M}
  {i o i' o' : HamiltonianChord P lo hi}

/-- Agreement of the exact native limit on finite windows fixes the entire
compactified map and hence both complete Hamiltonian paths (not only their
limiting points in the intersection). -/
theorem native_endpoint_completion_unique_full_chords
    (v : Strip P i o) (w : Strip P i' o')
    (hMap : EqOn v.complexMap w.complexMap complexStrip) :
    v.map = w.map ∧ i = i' ∧ o = o' := by
  have hFull : v.map = w.map := by
    apply compactStripMap_ext
    intro s t
    let z := Complex.equivRealProdCLM.symm (s, (t : ℝ))
    have hz : z ∈ complexStrip := t.property
    have h := hMap hz
    unfold Strip.complexMap at h
    simp only [Function.comp_apply, z, Complex.equivRealProdCLM.apply_symm_apply, stripMap] at h
    change v.map (stripParameter s, chordParameter (t : ℝ)) =
      w.map (stripParameter s, chordParameter (t : ℝ)) at h
    rwa [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property] at h
  refine ⟨hFull, Subtype.ext (ContinuousMap.ext fun t ↦ ?_),
    Subtype.ext (ContinuousMap.ext fun t ↦ ?_)⟩
  · rw [← v.atInput t, ← w.atInput t, hFull]
  · rw [← v.atOutput t, ← w.atOutput t, hFull]

/-- The window readout may be written with the actual completed native strip
as its target, with exactly the original sequence and all same-source jets.
The completion agrees off the original finite puncture set; no
convergence through a puncture or equality of outward extensions is used. -/
theorem native_endpoint_completed_window_convergence
    {v : ℂ → M} {f : ℕ → ℂ → M} {Z : Finset (ℝ × ℝ)}
    (h : NativeEscapingLimit P lo hi K f Z v) (w : Strip P i o)
    (hMap : EqOn w.complexMap v (complexUnpunctured Z)) :
    TendstoLocallyUniformlyOn f w.complexMap atTop (complexUnpunctured Z) ∧
    ∀ q k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I q ∘ f n) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I q ∘ w.complexMap) complexStrip) atTop
      (complexUnpunctured Z ∩ w.complexMap ⁻¹' (extChartAt I q).source) := by
  obtain ⟨_,_,hVal,_,_,_,hJet⟩ := h
  refine ⟨hVal.congr_right (fun z hz ↦ (hMap hz).symm), ?_⟩
  intro q k
  have hDom : complexUnpunctured Z ∩ w.complexMap ⁻¹' (extChartAt I q).source =
      complexUnpunctured Z ∩ v ⁻¹' (extChartAt I q).source := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, by simpa only [mem_preimage, ← hMap hz.1] using hz.2⟩
    · intro hz
      exact ⟨hz.1, by simpa only [mem_preimage, hMap hz.1] using hz.2⟩
  rw [hDom]
  refine (hJet q k).congr_right (fun z hz ↦ ?_)
  have hOpen : IsOpen (Complex.equivRealProdCLM ⁻¹' (Z : Set (ℝ × ℝ))ᶜ) :=
    Z.finite_toSet.isClosed.isOpen_compl.preimage Complex.equivRealProdCLM.continuous
  have he : v =ᶠ[𝓝[complexStrip] z] w.complexMap :=
    eventuallyEq_of_mem (inter_mem_nhdsWithin complexStrip (hOpen.mem_nhds hz.1.2))
      (fun _ hx ↦ (hMap hx).symm)
  exact (he.fun_comp (extChartAt I q)).iteratedFDerivWithin_eq
    (congrArg (extChartAt I q) (hMap hz.1).symm) k

/-- Attaching an isolated exact realization picks a point of the original
compact fibre, preserving the endpoint datum and both full chord paths. -/
theorem native_endpoint_completed_rigid_mem
    {D : ContinuationData form} {lower upper : ChordInterval → Set M}
    {ends : Bool → StripData form} {left right : Bool → Set M}
    (h : SignedRigidEndCompactification D lower upper ends left right) (positive : Bool)
    {x y : HamiltonianChord (ends positive) (left positive) (right positive)}
    (w : {w : Strip (ends positive) x y // w.Nonstationary})
    (hIso : IsOpen ({stripPoint (ends positive) x y w} : Set (StripModuli x y))) :
    ∃ C : Set (StripModuli x y), IsCompact C ∧
      C = {q : StripModuli x y | IsOpen ({q} : Set (StripModuli x y))} ∧
      stripPoint (ends positive) x y w ∈ C := by
  exact ⟨_, h.isCompact_fibre positive x y, rfl, hIso⟩

/-- Alignment can start from an already chosen strict clock, as in an
ordered continuation limit. The resulting equality is of the native maps
on the entire compact square, including the two original chord paths. -/
theorem signed_rigid_ends_shared_compactified_maps
    {D : ContinuationData form} {lower upper : ChordInterval → Set M}
    {ends : Bool → StripData form} {left right : Bool → Set M}
    (h : SignedRigidEndCompactification D lower upper ends left right)
    (x y : ∀ j : Bool, HamiltonianChord (ends j) (left j) (right j))
    (u : ∀ j, ℕ → {w : Strip (ends j) (x j) (y j) // w.Nonstationary})
    (hIso : ∀ j n, IsOpen ({stripPoint (ends j) (x j) (y j) (u j n)} :
      Set (StripModuli (x j) (y j))))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ∃ (τ : ℕ → ℕ)
      (w : ∀ j, {w : Strip (ends j) (x j) (y j) // w.Nonstationary})
      (shift : Bool → ℕ → ℝ),
      StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ j, IsOpen ({stripPoint (ends j) (x j) (y j) (w j)} :
        Set (StripModuli (x j) (y j)))) ∧
      ∀ j n, compactStripShift (shift j n) (u j ((σ ∘ τ) n)).val.map = (w j).val.map := by
  obtain ⟨τ,w,shift,hτ,hW,hMap⟩ :=
    h.shared_representatives x y (fun j n ↦ u j (σ n)) (fun j n ↦ hIso j (σ n))
  refine ⟨τ,w,shift,hτ,hσ.comp hτ,hW,fun j n ↦ compactStripMap_ext fun s t ↦ ?_⟩
  rw [compactStripShift_finite]
  exact hMap j n s t

end JainFirst.Unconditional.ContinuationEndpointCompactness

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.native_endpoint_completion_unique_full_chords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.native_endpoint_completion_unique_full_chords

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.native_endpoint_completed_window_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.native_endpoint_completed_window_convergence

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.signed_rigid_ends_shared_compactified_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.signed_rigid_ends_shared_compactified_maps
