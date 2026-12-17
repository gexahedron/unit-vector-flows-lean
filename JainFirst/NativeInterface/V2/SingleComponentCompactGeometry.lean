module

public import JainFirst.NativeInterface.V2.SingleComponentCalibration
import all JainFirst.NativeInterface.V2.SingleComponentCalibration
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.Floer.Disc
import all JainFirst.Floer.Polygon

/-! Three marked matches determine a disc gauge on its entire closed disc.
A compact portion of one limiting component is then tested against the
finitely many actual pulled parent punctures. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

/-- A disc automorphism is determined on the closed disc by three distinct
ordered marks. -/
theorem discGauge_eqOn_of_three_matches (f g : DiscAutomorphism) (p : Fin 3 → ℂ)
    (hInj : Injective p) (hDisc : ∀ i, p i ∈ closedDisc)
    (hMatch : ∀ i, f.toFun (p i) = g.toFun (p i)) :
    EqOn f.toFun g.toFun closedDisc := by
  let A := f.trans g.symm
  have hFix (i : Fin 3) : A.toFun (p i) = p i := by
    change g.invFun (f.toFun (p i)) = p i
    rw [hMatch i, g.inverse.1 (hDisc i)]
  have hJet := V4.discAutomorphism_tendsto_jets_of_three_matches (S := closedDisc) (K := closedDisc)
    (fun _ ↦ A) (fun _ ↦ p) (fun _ ↦ p) p hInj (fun _ ↦ tendsto_const_nhds)
    (fun _ ↦ tendsto_const_nhds) (fun _ ↦ hDisc) (fun _ ↦ hFix)
    Subset.rfl (V4.uniqueDiffOn_closedBall_of_pos (0 : ℂ) one_pos)
    (isCompact_closedBall 0 1) Subset.rfl 0
  have hU : TendstoUniformlyOn (fun (_ : ℕ) ↦ A.toFun) id atTop closedDisc := by
    simpa only [Metric.tendstoUniformlyOn_iff, dist_iteratedFDerivWithin_zero] using hJet
  intro z hz
  have he : A.toFun z = z :=
    tendsto_nhds_unique tendsto_const_nhds (hU.tendsto_at hz)
  change g.invFun (f.toFun z) = z at he
  calc
    f.toFun z = g.toFun (g.invFun (f.toFun z)) := (g.inverse.2 (f.mapsTo_closed hz)).symm
    _ = g.toFun z := congrArg g.toFun he

/-- A compact set on the limiting surface maps into the actual parent
surface once every pulled parent mark has entered its prescribed cluster. -/
theorem eventually_mapsTo_parentSurface_of_pulledPunctures
    {n m : ℕ} (ds : ℕ → Domain n) (d : Domain m) (φ : ℕ → DiscAutomorphism)
    (π : Fin (n+1) → Fin (m+1))
    (hπ : ∀ i, Tendsto (fun k ↦ (φ k).invFun ((ds k).puncture i)) atTop (𝓝 (d.puncture (π i))))
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ d.surface) :
    ∀ᶠ k in atTop, MapsTo (φ k).toFun K (ds k).surface := by
  have hAvoid (i : Fin (n+1)) :
      ∀ᶠ k in atTop, (φ k).invFun ((ds k).puncture i) ∉ K := by
    have h : d.puncture (π i) ∈ Kᶜ := fun ht ↦ (hKS ht).2 ⟨π i,rfl⟩
    exact (hπ i).eventually (hK.isClosed.isOpen_compl.mem_nhds h)
  filter_upwards [eventually_all.2 hAvoid] with k hk
  intro z hz
  have hzDisc : z ∈ closedDisc := (hKS hz).1
  refine ⟨(φ k).mapsTo_closed hzDisc,?_⟩
  rintro ⟨i,hi⟩
  have hInv := congrArg (φ k).invFun hi
  rw [(φ k).inverse.1 hzDisc] at hInv
  exact hk i (hInv.symm ▸ hz)

/-- Once the domain has converged, every compact portion of the limiting
surface lies on its moving source surface. -/
theorem eventually_subset_surface_of_domain_tendsto {m : ℕ} {ds : ℕ → Domain m} {d : Domain m}
    (hd : Tendsto ds atTop (𝓝 d)) {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ d.surface) :
    ∀ᶠ k in atTop, K ⊆ (ds k).surface := by
  have hA : Continuous (fun d : Domain m ↦ d.angle) := continuous_induced_dom
  have hMark (i : Fin (m+1)) : Continuous (fun d : Domain m ↦ d.puncture i) := by
    change Continuous (fun d : Domain m ↦ exp ((((d.angle i : ℝ) : ℂ)) * I))
    exact continuous_exp.comp ((continuous_ofReal.comp ((continuous_apply i).comp hA)).mul continuous_const)
  have hAvoid (i : Fin (m+1)) : ∀ᶠ k in atTop, (ds k).puncture i ∉ K := by
    have h : d.puncture i ∈ Kᶜ := fun ht ↦ (hKS ht).2 ⟨i,rfl⟩
    exact ((hMark i).continuousAt.tendsto.comp hd).eventually (hK.isClosed.isOpen_compl.mem_nhds h)
  filter_upwards [eventually_all.2 hAvoid] with k hk
  intro z hz
  refine ⟨(hKS hz).1,?_⟩
  rintro ⟨i,hi⟩
  exact hk i (hi.symm ▸ hz)

end JainFirst.NativeInterface.V2
