module

public import JainFirst.Pairwise.TrineLowEnergyModuli
public import JainFirst.Pairwise.TrineArcIsolation
public import JainFirst.Native.StationaryStripNeighborhood

/-! The actual stationary trine strips are isolated in their full parametrized
solution spaces. Local scalar classification excludes every moving strip with
equal endpoints, so no regularity or inverse-function theorem is required. -/

@[expose] public noncomputable section

open Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- Every critical chord point belongs to its actual open model component. -/
theorem globalArcEndPoint_mem_model (other input : Bool) :
    globalArcEndPoint other input ∈
      modelSwap other '' (localModelTube : Set TrineProduct) := by
  cases input
  · simpa only [globalArcMap_start] using
      globalArcMap_mem_model other false 1 zero_lt_one (chordStart,chordStart)
  · simpa only [globalArcMap_finish] using
      globalArcMap_mem_model other false 1 zero_lt_one (chordFinish,chordStart)

/-- Each prescribed stationary strip is an open point of its full solution space. -/
theorem prescribedStationaryStrip_isOpen
    (D : StripData trineProductForm) (ε : ℝ) (hε : 0<ε) (hsmall : ε^2≤1)
    (hH : ∀ t p, D.hamiltonian (t,p)=globalHamiltonian ε p)
    {U : Set TrineProduct} (hU : IsOpen U)
    (hCU : globalTrine ∩ globalEquators ⊆ U)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)
    (other input : Bool) :
    IsOpen ({chordStationaryStrip D (prescribedArcChord D ε hH other input)} :
      Set (Strip D (prescribedArcChord D ε hH other input)
        (prescribedArcChord D ε hH other input))) := by
  let W : Set TrineProduct := (modelSwap other '' (localModelTube : Set TrineProduct)) ∩ U
  have hW : IsOpen W :=
    ((modelSwap other).toHomeomorph.isOpenMap _ localModelTube.isOpen).inter hU
  apply isOpen_stationaryStrip_of_local_exclusion D _ hW
  · intro t
    exact ⟨globalArcEndPoint_mem_model other input,
      hCU (globalArcEndPoint_boundaries other input)⟩
  · intro u hu hns
    have hmodel : (∀ z, u.map z ∈ localModelTube) ∨
        (∀ z, u.map z ∈ swapLast '' (localModelTube : Set TrineProduct)) := by
      cases other
      · exact Or.inl (fun z ↦ by simpa [W,modelSwap] using (hu z).1)
      · exact Or.inr (fun z ↦ (hu z).1)
    have hJu (z : ℝ × ℝ) (hz : z ∈ openStrip)
        (w : TangentSpace I₃ (stripMap u.map z)) :
        D.complexStructure.tangentEndomorphism (z.2,stripMap u.map z) w=
          globalStructure (stripMap u.map z) w :=
      hJ z.2 ⟨hz.1.le,hz.2.le⟩ _ (hu (stripParameter z.1,chordParameter z.2)).2 w
    obtain ⟨other',negative,a,ha⟩ :=
      nativeStrip_exists_arc_translate_of_model ε hε hsmall hH u hns hmodel hJu
    have hends := nativeStrip_endpoints_of_arc_translate ε hε u other' negative a ha
    have he : (other',true)=(other',false) := globalArcEndPoint_injective
      ((hends.1 chordStart).symm.trans (hends.2 chordStart))
    exact Bool.noConfusion (congrArg Prod.snd he)

/-- At sufficiently small scale every actual chord has an isolated stationary strip. -/
theorem exists_scaledTrine_stationary_isOpen
    (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t,p)=globalHamiltonian 1 p)
    {U : Set TrineProduct} (hU : IsOpen U)
    (hCU : globalTrine ∩ globalEquators ⊆ U)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∀ x : HamiltonianChord (D.scaleHamiltonian ε) globalTrine globalEquators,
        IsOpen ({chordStationaryStrip (D.scaleHamiltonian ε) x} :
          Set (Strip (D.scaleHamiltonian ε) x x)) := by
  obtain ⟨δ,hδ,hchord⟩ := exists_scaledTrine_fourChord_bijective D hH
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro ε hε x
  have hεδ : ε ∈ Ioo (0 : ℝ) δ := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hsmall : ε^2≤1 := by
    have := hε.2.trans_le (min_le_right δ 1)
    nlinarith [hε.1]
  obtain ⟨b,rfl⟩ := (hchord ε hεδ).2 x
  apply prescribedStationaryStrip_isOpen (D.scaleHamiltonian ε) ε hε.1 hsmall
    (scaleHamiltonian_trine_hamiltonian D hH ε) hU hCU
  intro t ht p hp w
  rw [StripData.scaleHamiltonian_structure]
  exact hJ t ht p hp w

end JainFirst.Pairwise.TrineAmbient
