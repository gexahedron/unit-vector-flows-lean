module

public import JainFirst.Floer.AffineSmoothEndRadii
public import JainFirst.Floer.AffinePreparedHamiltonians
import all JainFirst.Floer.AffinePreparedHamiltonians
import all JainFirst.Floer.AffineMarginHamiltonianGluing
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts

/-! The exact prepared Hamiltonian varies jointly smoothly with the marked body. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {m n : ℕ}

theorem affineNeckDomain_angle_contDiff {d : (Fin m → ℝ) → Domain n}
    (hd : ContDiff ℝ ∞ (fun a ↦ (d a).angle)) (i : Fin n) :
    ContDiff ℝ ∞ (fun a ↦ (affineNeckDomain (d a) i).angle) := by
  apply contDiff_pi.mpr
  intro j
  exact (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) (neckFlag i j)).comp hd

set_option maxHeartbeats 800000 in
/-- Smoothness of the literal neck form in the marked domain, source, and target variables. -/
theorem affineNeckCovector_family_smooth {d : (Fin m → ℝ) → Domain n}
    (hd : ContDiff ℝ ∞ (fun a ↦ (d a).angle)) (P : StripData form) (i : Fin n) (w : ℂ) :
    ContMDiffOn (𝓘(ℝ,Fin m → ℝ).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun u : (Fin m → ℝ) × ℂ × M ↦ affineNeckCovector P.hamiltonian (d u.1) i u.2.1 u.2.2 w)
      {u | u.2.1 ∈ (d u.1).surface} := by
  let A := Fin m → ℝ
  let N (a : A) := affineNeckDomain (d a) i
  let S : Set (A × ℂ × M) := {u | u.2.1 ∈ (d u.1).surface}
  let Pm := 𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)
  have hN : ContDiff ℝ ∞ (fun a ↦ (N a).angle) := affineNeckDomain_angle_contDiff hd i
  have hsub : S ⊆ {u | u.1 ∈ (univ : Set A) ∧ u.2.1 ∈ (N u.1).surface} :=
    fun u hu ↦ ⟨mem_univ _,surface_subset_affineNeck _ _ hu⟩
  have h := UnaryStrip.polygonData_family_smooth P isOpen_univ hN.contDiffOn
  have hR : ContMDiffOn Pm 𝓘(ℝ) ∞ (fun u : A × ℂ × M ↦
      (UnaryStrip.polygonData P (N u.1)).hamiltonianReal u.2.1 u.2.2) S := h.1.mono hsub
  have hI : ContMDiffOn Pm 𝓘(ℝ) ∞ (fun u : A × ℂ × M ↦
      (UnaryStrip.polygonData P (N u.1)).hamiltonianImag u.2.1 u.2.2) S := h.2.1.mono hsub
  have hre : ContMDiffOn Pm 𝓘(ℝ) ∞ (fun _ : A × ℂ × M ↦ w.re) S := contMDiffOn_const
  have him : ContMDiffOn Pm 𝓘(ℝ) ∞ (fun _ : A × ℂ × M ↦ w.im) S := contMDiffOn_const
  refine ((hre.mul hR).add (him.mul hI)).congr ?_
  intro u _
  change affineNeckCovector P.hamiltonian (d u.1) i u.2.1 u.2.2 w =
    w.re * (UnaryStrip.polygonData P (N u.1)).hamiltonianReal u.2.1 u.2.2 +
      w.im * (UnaryStrip.polygonData P (N u.1)).hamiltonianImag u.2.1 u.2.2
  rw [← PolygonData.hamiltonianForm_apply, neckPolygonData_form]

namespace AffineEndRadii

variable {d : (Fin m → ℝ) → Domain n} {hn : 1 ≤ n}

theorem cap_family_contDiffAt (R : ∀ a, AffineEndRadii (d a) hn)
    (hd : ContDiff ℝ ∞ (fun a ↦ (d a).angle)) (i : Fin n)
    (hR : ContDiff ℝ ∞ (fun a ↦ (R a).input i)) {u : (Fin m → ℝ) × ℂ}
    (hu : u.2 ∈ (d u.1).surface) :
    ContDiffAt ℝ ∞ (fun q : (Fin m → ℝ) × ℂ ↦ (R q.1).cap i q.2) u := by
  let A := Fin m → ℝ
  have hd' : ContDiffAt ℝ ∞ (fun q : A × ℂ ↦ (d q.1).angle) u :=
    (hd.comp contDiff_fst).contDiffAt
  have hW := contDiffAt_outputHalfPlaneCoordinate (d := d ∘ Prod.fst) (z := Prod.snd)
    hd' contDiffAt_snd hu
  have hC := ofRealCLM.contDiff.contDiffAt.comp u (contDiffAt_finiteCoordinate (d := d ∘ Prod.fst) hd' i)
  have hScale := ((hR.comp contDiff_fst).contDiffAt (x := u)).inv ((R u.1).input_pos i).ne'
  exact capBump.contDiffAt.comp u (hScale.smul (hW.sub hC))

set_option maxHeartbeats 800000 in
theorem preparedForm_family_smooth (R : ∀ a, AffineEndRadii (d a) hn)
    (hd : ContDiff ℝ ∞ (fun a ↦ (d a).angle))
    (hR : ∀ i, ContDiff ℝ ∞ (fun a ↦ (R a).input i)) (P : Fin (n + 1) → StripData form) (w : ℂ) :
    ContMDiffOn (𝓘(ℝ,Fin m → ℝ).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun u : (Fin m → ℝ) × ℂ × M ↦ (R u.1).preparedForm P u.2.1 u.2.2 w)
      {u | u.2.1 ∈ (d u.1).surface} := by
  let A := Fin m → ℝ
  let Q : Set (A × ℂ) := {u | u.2 ∈ (d u.1).surface}
  let S : Set (A × ℂ × M) := {u | u.2.1 ∈ (d u.1).surface}
  let Pm := 𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)
  let F (u : A × ℂ × M) : A × ℂ := (u.1,u.2.1)
  have hF : ContMDiffOn Pm 𝓘(ℝ,A × ℂ) ∞ F S :=
    contMDiffOn_fst.prodMk_space ((contMDiff_fst.comp contMDiff_snd).contMDiffOn)
  have hMap : MapsTo F S Q := fun _ h ↦ h
  have hBase := affineNeckCovector_family_smooth hd (P 0) (⟨0,hn⟩ : Fin n) w
  simp only [preparedForm, add_apply, sum_apply, smul_apply, sub_apply, smul_eq_mul]
  refine hBase.add (contMDiffOn_finsetSum fun i _ ↦ ?_)
  have hCap : ContDiffOn ℝ ∞ (fun u : A × ℂ ↦ (R u.1).cap i u.2) Q :=
    fun u hu ↦ (cap_family_contDiffAt R hd i (hR i) hu).contDiffWithinAt
  exact (hCap.contMDiffOn.comp hF hMap).mul
    ((affineNeckCovector_family_smooth hd (P i.succ) i w).sub hBase)

/-- The canonical smooth radii give the actual family of prepared one-forms. -/
theorem smoothRadii_preparedForm_family_smooth (hd : ContDiff ℝ ∞ (fun a ↦ (d a).angle))
    (P : Fin (n + 1) → StripData form) (w : ℂ) :
    ContMDiffOn (𝓘(ℝ,Fin m → ℝ).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun u : (Fin m → ℝ) × ℂ × M ↦ (smoothAffineEndRadii (d u.1) hn).preparedForm P u.2.1 u.2.2 w)
      {u | u.2.1 ∈ (d u.1).surface} :=
  preparedForm_family_smooth (fun a ↦ smoothAffineEndRadii (d a) hn) hd
    (fun i ↦ contDiff_iff_contDiffAt.mpr fun _ ↦ smoothAffineEndRadii_input_contDiffAt hn hd.contDiffAt i) P w

end AffineEndRadii

end JainFirst.NativeInterface.V2.MarkedAffineSplice
