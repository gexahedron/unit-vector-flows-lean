module

public import JainFirst.Floer.PolygonDataTransport
public import JainFirst.Floer.PolygonCalculus
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
Hamiltonian covectors glue on a covered sewn surface when their actual
pullbacks agree on overlaps. The cuts need only be relatively open in the
punctured components, so the proof includes boundary sides.
-/

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

private theorem inv_mem_cut_iff {U : Set ℂ} (g : DiscAutomorphism) (hU : U ⊆ closedDisc) {y : ℂ}
    (hy : y ∈ closedDisc) : g.invFun y ∈ U ↔ y ∈ g.toFun '' U := by
  constructor
  · intro hz
    exact ⟨g.invFun y, hz, g.inverse.2 hy⟩
  · rintro ⟨z, hz, rfl⟩
    rw [g.inverse.1 (hU hz)]
    exact hz

private theorem cutImage_open {n : ℕ} {d : PolygonDomain n} {U S : Set ℂ}
    (g : DiscAutomorphism) (hU : U ⊆ d.surface) (hS : S ⊆ closedDisc)
    (hopen : IsOpen {z : d.surface | z.val ∈ U}) :
    IsOpen {z : S | z.val ∈ g.toFun '' U} := by
  obtain ⟨V, hV, he⟩ := isOpen_induced_iff.mp hopen
  let G (z : S) := g.invFun z.val
  have hG : Continuous G := continuousOn_iff_continuous_domRestrict.mp (g.continuous_inv.mono hS)
  have hEq : {z : S | z.val ∈ g.toFun '' U} = G ⁻¹' ((range d.puncture)ᶜ ∩ V) := by
    ext y
    have hy := hS y.property
    change y.val ∈ g.toFun '' U ↔ g.invFun y.val ∈ (range d.puncture)ᶜ ∩ V
    rw [← inv_mem_cut_iff g (fun _ hz ↦ (hU hz).1) hy]
    constructor
    · intro hz
      exact ⟨(hU hz).2, (Set.ext_iff.mp he ⟨_, hU hz⟩).mpr hz⟩
    · rintro ⟨hpun, hz⟩
      have hsurf : g.invFun y.val ∈ d.surface := ⟨g.mapsTo_closed_inv hy, hpun⟩
      exact (Set.ext_iff.mp he ⟨g.invFun y.val, hsurf⟩).mp hz
  rw [hEq]
  exact (d.isOpen_compl_punctures.inter hV).preimage hG

omit [IsManifold I ∞ M] in
private theorem contMDiffOn_of_relativelyOpen_cuts {ι : Type} {S : Set ℂ} {U : ι → Set ℂ}
    (hsub : ∀ i, U i ⊆ S) (hopen : ∀ i, IsOpen {z : S | z.val ∈ U i})
    (hcover : S ⊆ ⋃ i, U i) {f : ℂ × M → ℝ}
    (hf : ∀ i, ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ f (U i ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ f (S ×ˢ univ) := by
  intro p hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hp.1)
  obtain ⟨V, hV, he⟩ := isOpen_induced_iff.mp (hopen i)
  have he' (z : S) : z.val ∈ V ↔ z.val ∈ U i := Set.ext_iff.mp he z
  have hset : U i ×ˢ (univ : Set M) = (S ×ˢ univ) ∩ (V ×ˢ univ) := by
    ext w
    constructor
    · intro hw
      exact ⟨⟨hsub i hw.1, hw.2⟩, ⟨(he' ⟨w.1, hsub i hw.1⟩).mpr hw.1, hw.2⟩⟩
    · rintro ⟨hS, hW⟩
      exact ⟨(he' ⟨w.1, hS.1⟩).mp hW.1, hW.2⟩
  have hpV : p ∈ V ×ˢ (univ : Set M) := ⟨(he' ⟨p.1, hp.1⟩).mpr hi, hp.2⟩
  apply (hf i p ⟨hi, hp.2⟩).mono_of_mem_nhdsWithin
  rw [hset]
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ((hV.prod isOpen_univ).mem_nhds hpV))

/-- A source Hamiltonian covector expressed in the parent coordinates of an actual patch. -/
def sewingImageHamiltonianForm {n : ℕ} {d : PolygonDomain n} (D : PolygonData d form)
    (g : DiscAutomorphism) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  (D.hamiltonianForm (g.invFun z) x).comp (fderivWithin ℝ g.invFun closedDisc z)

private theorem sewingImageHamiltonianForm_smooth {n : ℕ} {d : PolygonDomain n} (D : PolygonData d form)
    (g : DiscAutomorphism) {U : Set ℂ} (hU : U ⊆ d.surface) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
      (fun p : ℂ × M ↦ sewingImageHamiltonianForm D g p.1 p.2 v) ((g.toFun '' U) ×ˢ univ) := by
  let V := g.toFun '' U
  let a := g.symm
  let w : ℂ → ℂ := fun z ↦ fderivWithin ℝ a.toFun closedDisc z v
  have hV : V ⊆ closedDisc := by
    rintro z ⟨y, hy, rfl⟩
    exact g.mapsTo_closed (hU hy).1
  have hmap : MapsTo a.toFun V d.surface := fun _ hy ↦
    hU ((inv_mem_cut_iff g (fun _ hz ↦ (hU hz).1) (hV hy)).mpr hy)
  have hDv : ContDiffOn ℝ ∞ w V := ((a.contDiffOn_closedDisc.fderivWithin
    DiscAutomorphism.uniqueDiffOn_closedDisc (m := ∞) (by simp)).clm_apply contDiffOn_const).mono hV
  have hfst : MapsTo (Prod.fst : ℂ × M → ℂ) (V ×ˢ univ) V := fun _ hp ↦ hp.1
  have hRe : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ (w p.1).re) (V ×ˢ univ) :=
    (Complex.reCLM.contDiff.comp_contDiffOn hDv).contMDiffOn.comp contMDiffOn_fst hfst
  have hIm : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ (w p.1).im) (V ×ˢ univ) :=
    (Complex.imCLM.contDiff.comp_contDiffOn hDv).contMDiffOn.comp contMDiffOn_fst hfst
  have hP : ContMDiffOn (𝓘(ℝ, ℂ).prod I) (𝓘(ℝ, ℂ).prod I) ∞
      (fun p : ℂ × M ↦ (a.toFun p.1, p.2)) (V ×ˢ univ) :=
    ((a.contDiffOn_closedDisc.mono hV).contMDiffOn.comp contMDiffOn_fst hfst).prodMk contMDiffOn_snd
  have hPM : MapsTo (fun p : ℂ × M ↦ (a.toFun p.1, p.2)) (V ×ˢ univ) (d.surface ×ˢ univ) :=
    fun _ hp ↦ ⟨hmap hp.1, hp.2⟩
  refine ((hRe.mul (D.smoothReal.comp hP hPM)).add (hIm.mul (D.smoothImag.comp hP hPM))).congr ?_
  intro p _
  change D.hamiltonianForm (a.toFun p.1) p.2 (w p.1) = _
  simp [PolygonData.hamiltonianForm_apply, Function.comp_def]

private theorem on_image_transition {A B : DiscAutomorphism} {y : ℂ} (hy : y ∈ closedDisc) :
    (A.trans B.symm).toFun (A.invFun y) = B.invFun y := by
  change B.invFun (A.toFun (A.invFun y)) = _
  rw [A.inverse.2 hy]

private theorem on_image_transition_derivative (A B : DiscAutomorphism) {y : ℂ} (hy : y ∈ closedDisc)
    (v : ℂ) : fderivWithin ℝ (A.trans B.symm).toFun closedDisc (A.invFun y)
        (fderivWithin ℝ A.invFun closedDisc y v) = fderivWithin ℝ B.invFun closedDisc y v := by
  let f := A.trans B.symm
  have hc := A.symm.fderivWithin_closedDisc_comp f hy
  have hEq : EqOn (f.toFun ∘ A.invFun) B.invFun closedDisc := fun _ h ↦ on_image_transition h
  change fderivWithin ℝ (f.toFun ∘ A.invFun) closedDisc y = _ at hc
  rw [fderivWithin_congr' hEq hy] at hc
  exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) hc.symm

private noncomputable def gluedHamiltonianCovector {ι : Type} (S : Set ℂ) (V : ι → Set ℂ)
    (K : ι → ℂ → M → ℂ →L[ℝ] ℝ) (hcover : S ⊆ ⋃ i, V i) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ := by
  classical
  exact if hz : z ∈ S then K (mem_iUnion.mp (hcover hz)).choose z x else 0

omit [MetricSpace M] in
private theorem gluedHamiltonianCovector_eq {ι : Type} {S : Set ℂ} {V : ι → Set ℂ}
    (K : ι → ℂ → M → ℂ →L[ℝ] ℝ) (hcover : S ⊆ ⋃ i, V i) (hsub : ∀ i, V i ⊆ S)
    (hK : ∀ i j z, z ∈ V i → z ∈ V j → ∀ x, K i z x = K j z x)
    (i : ι) {z : ℂ} (hz : z ∈ V i) (x : M) : gluedHamiltonianCovector S V K hcover z x = K i z x := by
  let hS := hsub i hz
  rw [gluedHamiltonianCovector, dite_eq_left hS]
  exact hK _ i z (mem_iUnion.mp (hcover hS)).choose_spec hz x

/-- Glue the actual Hamiltonian covectors on a covered sewn surface. The
transition hypothesis is the equality of the prescribed source covectors
under the actual relative disc gauges on the intersections. -/
theorem glueSewingHamiltonianForm {ι : Type} {n : ι → ℕ} {d : (i : ι) → PolygonDomain (n i)}
    (D : (i : ι) → PolygonData (d i) form) (S : Set ℂ) (hS : S ⊆ closedDisc)
    (U : ι → Set ℂ) (g : ι → DiscAutomorphism)
    (hU : ∀ i, U i ⊆ (d i).surface) (hopen : ∀ i, IsOpen {z : (d i).surface | z.val ∈ U i})
    (hcover : (⋃ i, (g i).toFun '' U i) = S)
    (hmatch : ∀ i j z, z ∈ U i → ((g i).trans (g j).symm).toFun z ∈ U j → ∀ x v,
      let f := (g i).trans (g j).symm
      (D j).hamiltonianForm (f.toFun z) x (fderivWithin ℝ f.toFun closedDisc z v) =
        (D i).hamiltonianForm z x v) :
    ∃ K : ℂ → M → ℂ →L[ℝ] ℝ,
      (∀ v, ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ K p.1 p.2 v) (S ×ˢ univ)) ∧
      (∀ i z, z ∈ (g i).toFun '' U i → ∀ x, K z x = sewingImageHamiltonianForm (D i) (g i) z x) ∧
      ∀ i z, z ∈ U i → ∀ x v,
        K ((g i).toFun z) x (fderivWithin ℝ (g i).toFun closedDisc z v) = (D i).hamiltonianForm z x v := by
  let V (i : ι) := (g i).toFun '' U i
  let K (i : ι) := sewingImageHamiltonianForm (D i) (g i)
  have hScover : S ⊆ ⋃ i, V i := hcover.ge
  have hsub (i : ι) : V i ⊆ S := by
    intro y hy
    rw [← hcover]
    exact mem_iUnion.mpr ⟨i, hy⟩
  have hP (i j : ι) (y : ℂ) (hi : y ∈ V i) (hj : y ∈ V j) (x : M) : K i y x = K j y x := by
    have hy : y ∈ closedDisc := hS (hsub i hi)
    have hi' := (inv_mem_cut_iff (g i) (fun _ hz ↦ (hU i hz).1) hy).mpr hi
    have hj' := (inv_mem_cut_iff (g j) (fun _ hz ↦ (hU j hz).1) hy).mpr hj
    have ht : ((g i).trans (g j).symm).toFun ((g i).invFun y) = (g j).invFun y := on_image_transition hy
    apply ContinuousLinearMap.ext
    intro v
    have h := hmatch i j ((g i).invFun y) hi' (ht.symm ▸ hj') x (fderivWithin ℝ (g i).invFun closedDisc y v)
    dsimp only at h
    rw [ht, on_image_transition_derivative (g i) (g j) hy v] at h
    exact h.symm
  let G := gluedHamiltonianCovector S V K hScover
  have hG (i : ι) {z : ℂ} (hz : z ∈ V i) (x : M) : G z x = K i z x :=
    gluedHamiltonianCovector_eq K hScover hsub hP i hz x
  refine ⟨G, ?_, fun i z hz x ↦ hG i hz x, ?_⟩
  · intro v
    apply contMDiffOn_of_relativelyOpen_cuts hsub (fun i ↦ cutImage_open (g i) (hU i) hS (hopen i)) hScover
    intro i
    exact (sewingImageHamiltonianForm_smooth (D i) (g i) (hU i) v).congr fun p hp ↦
      congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) (hG i hp.1 p.2)
  · intro i z hz x v
    rw [hG i (mem_image_of_mem _ hz) x]
    change (D i).hamiltonianForm ((g i).invFun ((g i).toFun z)) x
      (fderivWithin ℝ (g i).invFun closedDisc ((g i).toFun z)
        (fderivWithin ℝ (g i).toFun closedDisc z v)) = _
    rw [(g i).inverse.1 (hU i hz).1, inverse_differential (g i) (hU i hz).1 v]

end JainFirst.NativeInterface.V2
