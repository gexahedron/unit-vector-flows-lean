## JainFirst/Unconditional/DiscCollarPreglueCloseness/PaperApplication.lean

SHA256 5a7cf2e6ce2c07c15cd56c2a9902c9ae24bef03ed1846feaec26382f5dd349ba

```lean
112:       (2 * Real.pi) w)
113:     (node : ℝ) :
114:     Tendsto (fun n ↦ dist
115:       ((w n).val.longitudinalShift (reading.node n - node)).map
116:       (trineFibrePreglue a node (reading.scale_pos n))) atTop (𝓝 0) := by
117:   exact nativeWholeSquareClose_of_retainedReading isSymplectic_trineProductForm
118:     trineSpatialInclusion_isometry trineSpatialInclusion_isImmersion
119:     (trineArcBrane_lagrangian false) (trineArcBrane_lagrangian true)
120:     (trineArcBrane_support false).symm (trineArcBrane_support true).symm
121:     (trineDisc_chordInitial_discrete F aL hε hπ)
122:     (fibreDisc a) w reading
123:     (trineFibreDisc_area_two_pi F aL a) node
124: 
125: end Trine
126: 
127: end JainFirst.Unconditional.DiscCollarPreglueCloseness
```

## JainFirst/Unconditional/DiscSliceCoordinates/Consumer.lean

SHA256 f012c386e90bb039975179a9570fd7c2b49395952fca8e6e2ea3c16ffe5d187b

```lean
43: section supplies the source, region, map and physical value reader. -/
44: theorem retained_joint_coordinates_original_contract
45:     (W : RetainedJointOriginalDiscW P δ)
46:     (U : RetainedJointOriginalUniformFrames W) (hw : StageWeight G φ P δ)
47:     (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL) :
48:     ∃ η > (0 : ℝ), ∃ C > (0 : ℝ),
49:       (∀ (stage : Finset E) (c : RetainedOrdinaryDiscCarrier P stage)
50:         (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
51:         ∀ w : Strip (P.data stage) c.1 c.1,
52:           dist w.map (ordinaryPreglue c.2.2 node hε) < η →
53:           let Q := W.ordinaryMeasured stage c node ε hε
54:           ∃ b : FaceConformalW1p c.2.1 node ε δ Q.native.chart.planes,
55:             b ∈ Q.region ∧ Q.map b = w.map ∧
56:               ‖Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm b)‖ ≤
57:                 C * dist w.map (ordinaryPreglue c.2.2 node hε)) ∧
58:       (∀ (j : RetainedOriginalTrineDiscCarrier F aL)
59:         (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
60:         ∀ w : Strip (F.data aL) j.1 j.1,
61:           dist w.map (TrineFace.preglue j.2.2 node hε) < η →
62:           let Q := W.trineMeasured j.1 j.2.1 j.2.2 node ε hε
63:           ∃ b : FaceConformalW1p j.2.1 node ε δ Q.native.chart.planes,
64:             b ∈ Q.region ∧ Q.map b = w.map ∧
65:               ‖Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm b)‖ ≤
66:                 C * dist w.map (TrineFace.preglue j.2.2 node hε)) := by
67:   obtain ⟨η, hη, hOrdinary, hTrine⟩ :=
68:     exists_joint_original_coordinates W U hw hPacket
69:   exact ⟨η, hη, U.bound, U.bound_pos, hOrdinary, hTrine⟩
70: 
71: end JainFirst.Unconditional.DiscSliceCoordinates
```

## JainFirst/Unconditional/DiscSliceCoordinates/Inverse.lean

SHA256 796d1988af5a4d327a644d83d93ceabf60d8b1fde0fdd269def002bcda06e721

```lean
133:     ContinuousLinearMap.inr_apply] using h
134: 
135: /-- The analogous actual inverse field for every original local-S face.
136: The original tuple tube, full marked face, weight and chosen transport
137: are retained. The bound is the same U.bound as for ordinary stages. -/
138: theorem exists_trine_smooth_inverse_fields
139:     (W : RetainedJointOriginalDiscW P δ) (U : RetainedJointOriginalUniformFrames W) :
140:     ∃ η > (0 : ℝ), ∀ (j : RetainedOriginalTrineDiscCarrier F aL)
141:       (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
142:       let S := (W.trineMeasured j.1 j.2.1 j.2.2 node ε hε).native.tube
143:       ∀ q : C(Square,TP), ContMDiffOn 𝓘(ℝ,Point) TI ∞ (stripMap q) Floer.closedStrip →
144:         dist q (S.map 0) < η →
145:         ∃ ξ : Point → TF, ContDiffOn ℝ ∞ ξ Floer.closedStrip ∧
146:           ∀ z ∈ Floer.closedStrip, ξ z ∈ ball (0 : TF) (U.radius/2) ∧
147:             S.tube (z,ξ z) = stripMap q z ∧
148:             ‖ξ z‖ ≤ U.bound * dist q (S.map 0) := by
149:   have hLoc : IsUniformlyLocallyConnected (univ : Set TP) :=
150:     ambient_uniformlyLocallyConnected (I := TI)
151:   obtain ⟨η,hη,hUse⟩ := exists_uniform_spatial_inverse_radius (I := TI)
152:     hLoc U.radius_pos U.bound_pos
153:   refine ⟨η,hη,fun j node ε hε hε₁ ↦ ?_⟩
154:   dsimp only
155:   let Q := (W.trineMeasured j.1 j.2.1 j.2.2 node ε hε).native
156:   let S := Q.tube
157:   let f := TrineFace.preglue j.2.2 node hε
158:   let T := (W.trineFrames j.1 j.2.1 j.2.2).transport node ε hε
159:   let χ := trineSpatialResidualFeatureMap f T
160:   let H := trineSpatialResidualAmbient f
161:   let ι := trineSpatialInclusion
```

## JainFirst/Unconditional/DiscSliceCoordinates/Completion.lean

SHA256 1688879679ea0f4feceb403f47f8774599866f31c3a4a205953c605755c8b6af

```lean
120: 
121: /-- Completion and full compactified-map recovery in the same measured
122: section.  Only the coordinate values are required to be small; no
123: smallness of the weighted source norm is used or asserted. -/
124: theorem exists_conformal_state_of_exp_decay
125:     (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)
126:     (q : C(Square, M)) {rate C R r : ℝ}
127:     (hrate : δ < rate) (hr : 0 ≤ r) (hrQ : r < Q.native.tube.radius)
128:     (ξ : Point → E) (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
129:     (hplanes : ∀ s, ξ (s, 0) ∈ Q.native.chart.planes false s ∧
130:       ξ (s, 1) ∈ Q.native.chart.planes true s)
131:     (hsmall : ∀ z ∈ closedStrip, ‖ξ z‖ ≤ r)
132:     (hdec : ∀ z ∈ closedStrip, R ≤ |z.1| →
133:       ‖(ξ z, fderivWithin ℝ ξ closedStrip z (1, 0),
134:         fderivWithin ℝ ξ closedStrip z (0, 1))‖ ≤
135:           C * Real.exp (-(rate * |z.1|)))
136:     (hTube : ∀ z ∈ closedStrip, Q.native.tube.tube (z, ξ z) = stripMap q z) :
137:     ∃ b : FaceConformalW1p side node ε δ Q.native.chart.planes,
138:       b ∈ Q.region ∧ Q.map b = q ∧
139:       (∀ z ∈ closedStrip, Q.readValue b z = ξ z) ∧
140:       ‖Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm b)‖ ≤ r := by
141:   obtain ⟨a, ha, hJet, hValue⟩ := Q.native.tube.exists_regional_state_of_exp_decay
142:     hrate hr hrQ ξ hξ hplanes hsmall hdec
143:   have hMap := Q.native.tube.map_eq_of_smooth_representative a ha ξ hξ hJet q hTube
144:   have hNorm : ‖Q.native.tube.fullBoundedValue a‖ ≤ r := by
145:     apply (BoundedContinuousFunction.norm_le hr).mpr
146:     intro z
147:     rw [Q.native.tube.fullBoundedValue_apply,
148:       Q.native.tube.value_smooth ξ a hξ hJet]
149:     exact hsmall _ (closedStripValuePoint z).property
150:   refine ⟨Q.sourceEquiv a, ?_, ?_, ?_, ?_⟩
151:   · change Q.sourceEquiv.symm (Q.sourceEquiv a) ∈ Q.native.chart.region
152:     rw [Q.sourceEquiv.symm_apply_apply, ← Q.native.region_eq]
153:     exact ha
154:   · change Q.native.chart.map (Q.sourceEquiv.symm (Q.sourceEquiv a)) = q
155:     rw [Q.sourceEquiv.symm_apply_apply, ← Q.native.map_eq]
156:     exact hMap
157:   · intro z hz
158:     change Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm (Q.sourceEquiv a)) z = ξ z
159:     rw [Q.sourceEquiv.symm_apply_apply]
160:     exact hValue z hz
161:   · simpa only [Q.sourceEquiv.symm_apply_apply] using hNorm
162: 
163: end JainFirst.Unconditional.DiscSliceCoordinates
```

## JainFirst/Floer/V4/PairExistence/SpatialStripClassicalEquation.lean

SHA256 b98641f0106628dc52cff30d8b215640b96a731926027e3179069fc2525e6187

```lean
53:     coordinateWeakDerivative b =ᵐ[ν] fderiv ℝ (T.fullBoundedValue b : Point → E) :=
54:   (T.fullBoundedValue_hasWeakFDeriv hδ b).ae_eq
55:     (show ContDiffOn ℝ 1 (T.fullBoundedValue b : Point → E)
56:       JainFirst.Native.StripAnalysis.stripInterior from hξ).hasWeakFDerivOn_fderiv
57: 
58: /-- A completed state smooth on the closed strip is represented by the
59: weighted jet of its actual value, including both derivative slots. -/
60: theorem fullBoundedValue_rawJet_of_contDiffOn (hδ : 0 ≤ δ) (b : State)
61:     (hξ : ContDiffOn ℝ ∞ (T.fullBoundedValue b : Point → E) closedStrip) :
62:     (b.val : Point → E × E × E) =ᵐ[ν] stripJet δ (T.fullBoundedValue b : Point → E) := by
63:   have hξi : ContDiffOn ℝ 1 (T.fullBoundedValue b : Point → E) openStrip :=
64:     (hξ.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
65:   filter_upwards [T.fullBoundedValue_ae b, T.coordinateWeakDerivative_ae_fderiv hδ b hξi,
66:     ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hv hd hz
67:   have hds := DFunLike.congr_fun hd (1, 0)
68:   have hdt := DFunLike.congr_fun hd (0, 1)
69:   simp only [coordinateWeakDerivative, smul_apply, jetDerivativeL_apply, one_smul,
70:     zero_smul, add_zero, zero_add] at hds hdt
71:   have hcancel (x : E) : Real.exp (δ * |z.1|) • (Real.exp (-δ * |z.1|) • x) = x := by
72:     simp only [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
73:   unfold stripJet
74:   rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
75:   apply Prod.ext
76:   · exact (congrArg (Real.exp (δ * |z.1|) • ·) hv).trans (hcancel _)
77:       |>.symm
78:   · apply Prod.ext
79:     · exact ((congrArg (Real.exp (δ * |z.1|) • ·) hds).symm.trans (hcancel _)).symm
80:     · exact ((congrArg (Real.exp (δ * |z.1|) • ·) hdt).symm.trans (hcancel _)).symm
81: 
82: /-- Closed-strip smoothness puts an actual completed regional state in the
83: same represented core used by the geometric section realization. -/
84: theorem mem_core_of_fullBoundedValue_contDiffOn (hδ : 0 ≤ δ) {b : State}
85:     (hb : b ∈ T.region)
86:     (hξ : ContDiffOn ℝ ∞ (T.fullBoundedValue b : Point → E) closedStrip) : b ∈ T.core := by
87:   change b ∈ T.valueTube.region ∩ range (representedInclusion δ planes)
88:   exact ⟨hb, ⟨⟨(T.fullBoundedValue b, b), hξ,
89:     T.fullBoundedValue_rawJet_of_contDiffOn hδ b hξ⟩, rfl⟩⟩
90: 
91: variable (background : BoundedContinuousFunction Point Z) (U : Set Z)
92:   (hU : IsOpen U) (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
93:   (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
94:   (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
95: 
96: /-- Interior smoothness turns the actual completed weak equation into its
97: pointwise classical equation at every interior point. -/
98: theorem spatialSection_zero_classicalEquation_of_contDiffOn (hδ : 0 ≤ δ)
```

## JainFirst/Unconditional/DiscNonlinear/RetainedNativeDiscMeasuredOperator.lean

SHA256 43f370397171ba43b1953cb0adb6c58ad129181876935bb5458cb8828683f3a5

```lean
75:   exact Q.targetEquiv.toContinuousLinearMap.hasFDerivAt.comp 0 hD
76: 
77: /-- On smooth core states the measured equation reads the very same
78: original physical Floer residual in the very same tangent frame, with the
79: prescribed conformal source factor. -/
80: theorem equation_core_ae_actual_physical {b : Xε} (hb : b ∈ Q.core) :
81:     (Q.equation b : Point → E) =ᵐ[μa] fun z ↦
82:       a z • (Real.exp (δ * |z.1|) • Q.frame b z (stripResidual A (Q.map b) z)) := by
83:   obtain ⟨_, _, _, _, _, _, _, _, _, hPhys, _⟩ := Q.native.realized
84:   have hAC : μa ≪ μ := by
85:     rw [faceConformalMeasure_exact side node Q.scale_pos]
86:     exact withDensity_absolutelyContinuous _ _
87:   have hPhys₀ := ((hPhys (Q.sourceEquiv.symm b) hb).2).filter_mono hAC.ae_le
88:   have hMeas := faceMeasuredResidualEquiv_ae side node Q.scale_pos
89:     (Q.native.chart.sectionMap (Q.sourceEquiv.symm b))
90:   change (Q.equation b : Point → E) =ᵐ[μa] _ at hMeas
91:   filter_upwards [hMeas, hPhys₀] with z hm hp
92:   exact hm.trans (congrArg (fun v : E ↦ a z • v) hp)
93: 
94: /-- Passing to the true measured target creates or discards no zeros of
95: the original same retained section. -/
96: theorem equation_eq_zero_iff_native (b : Xε) :
97:     Q.equation b = 0 ↔ Q.native.chart.sectionMap (Q.sourceEquiv.symm b) = 0 := by
98:   change Q.targetEquiv (Q.native.chart.sectionMap (Q.sourceEquiv.symm b)) = 0 ↔ _
99:   constructor
100:   · intro h
101:     exact Q.targetEquiv.injective (h.trans (map_zero Q.targetEquiv).symm)
102:   · intro h
103:     rw [h, map_zero]
104: 
```

## JainFirst/Unconditional/DiscNonlinear/RetainedNativeDiscMeasuredData.lean

SHA256 b4e13a8f420986dd3d8707431da3d77a31e24016f6793e54d65597bc0e6309c9

```lean
69: local notation "Yε" => Lp E 4 (faceConformalMeasure side node ε)
70: 
71: def sourceEquiv : X₀ ≃L[ℝ] Xε :=
72:   faceConformalSourceEquiv side node Q.scale_pos δ Q.native.chart.planes
73: 
74: def targetEquiv : Y₀ ≃L[ℝ] Yε :=
75:   faceMeasuredResidualEquiv side node Q.scale_pos
76: 
77: /-- The actual measured source jets. The flat encoding used by Xε is
78: isometric to these literal slots in the prescribed conformal measure. -/
79: def measuredJets (b : Xε) : Lp (E × E × E) 4 (faceConformalMeasure side node ε) :=
80:   (faceConformalLpIsometry (E := E × E × E) side node Q.scale_pos).symm b.val
81: 
82: theorem measuredJets_norm (b : Xε) : ‖Q.measuredJets b‖ = ‖b‖ :=
83:   (faceConformalLpIsometry (E := E × E × E) side node Q.scale_pos).symm.norm_map b.val
84: 
85: def region : Set Xε := Q.sourceEquiv.symm ⁻¹' Q.native.chart.region
86: 
87: def core : Set Xε := Q.sourceEquiv.symm ⁻¹' Q.native.chart.core
88: 
89: def map (b : Xε) : C(Sq, M) :=
90:   Q.native.chart.map (Q.sourceEquiv.symm b)
91: 
92: def frame (b : Xε) (z : Point) :
93:     TangentSpace I (stripMap (Q.map b) z) ≃L[ℝ] E :=
94:   Q.native.chart.frame (Q.sourceEquiv.symm b) z
95: 
96: def physicalValue : Xε →L[ℝ] C₀(ClosedStripDomain, E) :=
97:   Q.native.tube.value.comp Q.sourceEquiv.symm.toContinuousLinearMap
98: 
99: def readValue (b : Xε) (z : Point) : E :=
100:   Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm b) z
101: 
102: theorem readValue_eq (b : Xε) (z : Point) :
103:     Q.readValue b z = Q.physicalValue b (closedStripValuePoint z) :=
104:   Q.native.tube.fullBoundedValue_apply (Q.sourceEquiv.symm b) z
105: 
106: def equation (b : Xε) : Yε :=
107:   Q.targetEquiv (Q.native.chart.sectionMap (Q.sourceEquiv.symm b))
108: 
109: def derivative : Xε →L[ℝ] Yε :=
110:   Q.targetEquiv.toContinuousLinearMap.comp
111:     (Q.native.linearization.comp Q.sourceEquiv.symm.toContinuousLinearMap)
```

## JainFirst/Unconditional/DiscNonlinear/RetainedJointOriginalDiscWMeasuredRemainder.lean

SHA256 61892031c5f53d507579086643cd8b7f6e5b7e322a183394d57bc5f32a9cf580

```lean
37: local notation "SCh" => HamiltonianChord (F.data aL) globalTrine globalEquators
38: 
39: /-- One fibre radius and one constant for the two measured remainders of
40: the same original W, for all actual ordinary and local-S faces. No
41: source-ball smallness or replacement of that W is used. -/
42: theorem exists_actual_uniform_measured_value_remainder
43:     (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
44:     (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains) :
45:     ∃ (r C : ℝ), 0 < r ∧ r < W.radius ∧ 0 < C ∧
46:       (∀ (j : RetainedOrdinaryDiscTag P) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
47:         let Q := W.ordinaryMeasured j.1 j.2 node ε hε
48:         ∀ (u v : FaceConformalW1p j.2.2.1 node ε δ Q.native.chart.planes),
49:           u ∈ Q.region → v ∈ Q.region →
50:           (∀ z ∈ Floer.closedStrip, Q.readValue u z ∈ ball (0 : Fibre) r) →
51:           (∀ z ∈ Floer.closedStrip, Q.readValue v z ∈ ball (0 : Fibre) r) →
52:           ‖remainder Q.equation Q.derivative u - remainder Q.equation Q.derivative v‖ ≤
53:             C * ((‖Q.physicalValue u‖ + ‖Q.physicalValue v‖) * ‖u-v‖ +
54:               ‖Q.physicalValue (u-v)‖ * (‖u‖ + ‖v‖))) ∧
55:       (∀ (x : SCh) (side : Bool) (b : RetainedOriginalTrineFaceFibre F aL x side)
56:         (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
57:         let Q := W.trineMeasured x side b node ε hε
58:         ∀ (u v : FaceConformalW1p side node ε δ Q.native.chart.planes),
59:           u ∈ Q.region → v ∈ Q.region →
60:           (∀ z ∈ Floer.closedStrip, Q.readValue u z ∈ ball (0 : E₃) r) →
61:           (∀ z ∈ Floer.closedStrip, Q.readValue v z ∈ ball (0 : E₃) r) →
62:           ‖remainder Q.equation Q.derivative u - remainder Q.equation Q.derivative v‖ ≤
63:             C * ((‖Q.physicalValue u‖ + ‖Q.physicalValue v‖) * ‖u-v‖ +
64:               ‖Q.physicalValue (u-v)‖ * (‖u‖ + ‖v‖))) := by
65:   obtain ⟨rₒ,Cₒ,hrₒ,hrW,hCₒ,hOrd⟩ := W.exists_ordinary_measured_value_remainder_bound hw hW
```

## JainFirst/Unconditional/Polygon/Close/SliceValueClose.lean

SHA256 95d16a2120fb93e93ec103e9d81cf4adedf070d326854155cabde17235dcc893

```lean
45: variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
46:   [NormedAddCommGroup F] [NormedSpace ℝ F]
47: 
48: /-- **Absorption.** A zero `y` of `f` whose first-order remainder at `0` is bounded by
49: `κ ν ‖y‖` (`ν` the size of its values), under an a priori estimate
50: `‖y‖ ≤ A ‖D y‖ + Γ` and `2 A κ ν ≤ 1`, satisfies `‖y‖ ≤ 2 (A ‖f 0‖ + Γ)`. -/
51: theorem norm_le_of_zero_of_apriori (f : E → F) (D : E →L[ℝ] F) {A Γ κ ν : ℝ} (hA : 0 ≤ A)
52:     {y : E} (hest : ‖y‖ ≤ A * ‖D y‖ + Γ) (hzero : f y = 0)
53:     (hrem : ‖remainder f D y‖ ≤ κ * ν * ‖y‖) (hsmall : 2 * A * κ * ν ≤ 1) :
54:     ‖y‖ ≤ 2 * (A * ‖f 0‖ + Γ) := by
55:   have hDy : D y = -(f 0) - remainder f D y := by
56:     unfold remainder
57:     rw [hzero]
58:     abel
59:   have hnorm : ‖D y‖ ≤ ‖f 0‖ + κ * ν * ‖y‖ := by
60:     rw [hDy]
61:     exact (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add le_rfl hrem)
62:   have h1 : ‖y‖ ≤ A * ‖f 0‖ + A * (κ * ν * ‖y‖) + Γ := by
63:     have := mul_le_mul_of_nonneg_left hnorm hA
64:     linarith
65:   have h2 : A * (κ * ν * ‖y‖) ≤ ‖y‖ / 2 := by
66:     have hy := norm_nonneg y
67:     nlinarith
68:   linarith
69: 
70: /-- **Absorption in the slice.** A zero in the range of a right inverse `Q` with `‖Q‖ ≤ A`
71: satisfies `‖y‖ ≤ 2 A ‖f 0‖` as soon as its remainder is `≤ κ ν ‖y‖` with `2 A κ ν ≤ 1`. -/
72: theorem norm_le_of_zero_mem_range (f : E → F) (D : E →L[ℝ] F) (Q : F →L[ℝ] E)
73:     (hDQ : D.comp Q = ContinuousLinearMap.id ℝ F) {A κ ν : ℝ} (hA : 0 ≤ A) (hQ : ‖Q‖ ≤ A)
74:     {y : E} (hy : y ∈ Q.range) (hzero : f y = 0)
75:     (hrem : ‖remainder f D y‖ ≤ κ * ν * ‖y‖) (hsmall : 2 * A * κ * ν ≤ 1) :
76:     ‖y‖ ≤ 2 * A * ‖f 0‖ := by
77:   obtain ⟨η, rfl⟩ := LinearMap.mem_range.1 hy
78:   have hη : D (Q η) = η := by
79:     have := congrArg (fun L : F →L[ℝ] F ↦ L η) hDQ
80:     simpa using this
81:   have hest : ‖Q η‖ ≤ A * ‖D (Q η)‖ + 0 := by
82:     rw [hη, add_zero]
83:     exact Q.le_of_opNorm_le hQ η
84:   have h := norm_le_of_zero_of_apriori f D hA hest hzero hrem hsmall
85:   have h' : ‖Q η‖ ≤ 2 * A * ‖f 0‖ := by linarith
86:   exact h'
87: 
88: /-- **Small-valued slice zeros are the Newton zero.** If `x` is the unique zero of `f` in the
89: slice `range Q` and the ball of radius `r`, with `2 A ‖f 0‖ ≤ r`, then every zero `y` in the
90: slice with `‖remainder f D y‖ ≤ κ ν ‖y‖` and `2 A κ ν ≤ 1` equals `x`. -/
91: theorem eq_of_zero_mem_range_of_remainder_value (f : E → F) (D : E →L[ℝ] F) (Q : F →L[ℝ] E)
92:     (hDQ : D.comp Q = ContinuousLinearMap.id ℝ F) {A κ ν r : ℝ} (hA : 0 ≤ A) (hQ : ‖Q‖ ≤ A)
93:     (hdefect : 2 * A * ‖f 0‖ ≤ r) {x : E}
94:     (huniq : ∀ y ∈ closedBall (0 : E) r, y ∈ Q.range → f y = 0 → y = x)
95:     {y : E} (hy : y ∈ Q.range) (hzero : f y = 0)
96:     (hrem : ‖remainder f D y‖ ≤ κ * ν * ‖y‖) (hsmall : 2 * A * κ * ν ≤ 1) : y = x := by
97:   refine huniq y ?_ hy hzero
98:   rw [mem_closedBall_zero_iff]
99:   exact (norm_le_of_zero_mem_range f D Q hDQ hA hQ hy hzero hrem hsmall).trans hdefect
100: 
101: end Abstract
102: 
103: section Spatial
104: 
105: variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
106:   [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
107:   [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
```

## JainFirst/Topology/ProperRay.lean

SHA256 d7d1608e7583f4a295427e7ae6c9fe803a8f7ee3c5d2ce0d8f401c6fb3443420

```lean
210:   reader_integer : ∀ n, theta (rayNat n) = times n
211:   reader_slab : ∀ (n : ℕ) (r : HalfRay), (n : ℝ) < r.val → r.val < (n : ℝ) + 1 →
212:     theta r ∈ oldWindow (times n)
213:   reader_prefix_bounded : ∀ R : ℝ, ∃ M : ℝ, ∀ r : HalfRay, r.val ≤ R → (theta r).val ≤ M
214:   reader_tends_to_infinity : Tendsto (fun r : HalfRay ↦ (theta r).val) atTop atTop
215:   reader_sequence_iff : ∀ r : ℕ → HalfRay,
216:     Tendsto (fun j ↦ (r j).val) atTop atTop ↔
217:       Tendsto (fun j ↦ (theta (r j)).val) atTop atTop
218: 
219: /-- The original proper native ray action, with no classification, extra
220: properness assumption, or strengthening of the compact-path prerequisite. -/
221: theorem exists_exactProperRay (hloc : LocallyReal Y)
222:     (c : HalfRay → Y) (hc : Continuous c) (he : EscapesCompacts c) :
223:     Nonempty (ExactProperRay c) := by
224:   let t := additiveLastHits c hc he
225:   obtain ⟨A, hAinj, hAwin⟩ := exists_additiveLastHit_arcs hloc c hc he
226:   let γ := pastedRay A
227:   have hγ : Continuous γ := continuous_pastedRay A
228:   have hi : Injective γ := by
229:     refine injective_pastedRay A hAinj ?_
230:     intro i j hij u v huv
231:     exact additive_arcs_crossing hc he hloc A hAinj hAwin (i := i) (j := j) hij (u := u) (v := v) huv
232:   have hStep : ∀ n, (t n).val + 1 ≤ (t (n + 1)).val := additiveLastHits_succ_lower c hc he
233:   have ht : Monotone (fun n ↦ (t n).val) :=
234:     monotone_nat_of_le_succ (fun n ↦ (le_add_of_nonneg_right zero_le_one).trans (hStep n))
235:   have ht0 : ∀ n : ℕ, (n : ℝ) ≤ (t n).val := nat_le_additiveLastHits c hc he
236:   have hLast : ∀ n : ℕ, ∀ u : HalfRay, c u = c (t n) → u.val ≤ (t n).val :=
237:     fun n _ h ↦ le_additiveLastHits_of_eq c hc he n h
238:   have hNat : ∀ n, γ (rayNat n) = c (t n) := pastedRay_nat A
239:   have hSlab : ∀ n, γ '' newSlab n ⊆ c '' oldWindow (t n) := by
240:     intro n
241:     change pastedRay A '' newSlab n ⊆ c '' oldWindow (t n)
242:     rw [image_newSlab_pastedRay]
243:     exact hAwin n
244:   have hclosed := isClosedMap_pastedRay_of_escape hloc he hγ t ht0 hSlab
245:   obtain ⟨θ, hθ, hθwin, hθnat⟩ := exists_pointwise_slab_reader t hNat hSlab
246:   have hbound := reader_bounded_prefix t θ ht hθwin
247:   have hlo := reader_lower_estimate t θ ht0 hθwin
248:   refine ⟨{
249:     gamma := γ
250:     times := t
251:     theta := θ
252:     gamma_continuous := hγ
253:     gamma_injective := hi
254:     gamma_proper := isProperMap_of_isClosedMap_of_inj hγ hi hclosed
255:     gamma_positive_open := isOpenEmbedding_aboveRay hloc hγ hi 0
256:     times_step := hStep
257:     strict_tails := image_rayAbove_eq_oldTail hloc hc hγ hi hclosed t ht hLast hNat hSlab
258:     reader_value := hθ
259:     reader_integer := hθnat
260:     reader_slab := ?_
261:     reader_prefix_bounded := hbound
262:     reader_tends_to_infinity := reader_tendsto_of_lower θ hlo
263:     reader_sequence_iff := reader_sequence_tendsto_iff θ hlo hbound
264:   }⟩
265:   intro n r hlo' hhi'
266:   have hnn : 0 ≤ r.val := Set.mem_Ici.mp r.property
267:   have hf : Nat.floor r.val = n := (Nat.floor_eq_iff hnn).mpr ⟨hlo'.le, hhi'⟩
268:   simpa only [hf] using hθwin r
269: 
270: end JainFirst.Topology.ProperRay
271: 
272: /-- info: 'JainFirst.Topology.ProperRay.image_rayAbove_eq_oldTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
273: #guard_msgs (whitespace := lax) in
274: #print axioms JainFirst.Topology.ProperRay.image_rayAbove_eq_oldTail
275: 
276: /-- info: 'JainFirst.Topology.ProperRay.exists_exactProperRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
277: #guard_msgs (whitespace := lax) in
278: #print axioms JainFirst.Topology.ProperRay.exists_exactProperRay
```

## JainFirst/HigherConvergenceLocal.lean

SHA256 4b9fd6770cf724e6c64515c9d9896f2d0979eee2451bf81611f16f7a8f43c3e8

```lean
31: 
32: /-- On a relative open part of a closed convex planar source, local eventual smoothness
33: and local eventual bounds on every canonical within derivative imply locally uniform
34: convergence of all those derivatives. The source must be the closure of its interior
35: locally at each of its points. -/
36: theorem tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
37:     {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
38:     {D U : Set ℂ} (hD : IsClosed D) (hconv : Convex ℝ D) (huniq : UniqueDiffOn ℝ D)
39:     (hthick : D ⊆ closure (interior D)) (hU : IsOpen U)
40:     {u : ℕ → ℂ → F} {v : ℂ → F}
41:     (hlim : ∀ z ∈ D ∩ U, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
42:     (hsm : ∀ x ∈ D ∩ U, ∃ r > 0, ∀ᶠ n in atTop,
43:       ContDiffOn ℝ ∞ (u n) (D ∩ ball x r))
44:     (hbd : ∀ x ∈ D ∩ U, ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop,
45:       ∀ z ∈ D ∩ closedBall x r, ‖iteratedFDerivWithin ℝ k (u n) D z‖ ≤ B) :
46:     ∀ k : ℕ, TendstoLocallyUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (u n) D)
47:       (iteratedFDerivWithin ℝ k v D) atTop (D ∩ U) := by
48:   intro k
49:   apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
50:   intro x hx
51:   obtain ⟨rs, hrs, hsm'⟩ := hsm x hx
```

## JainFirst/HigherJetHalfPlaneCoordinates.lean

SHA256 5ab5b11de5607db23cafae43949454c6ef3f61dc6794fd53a111e5d3795b23ec

```lean
44: 
45: /-- Smooth local target coefficients, converging in every order, give uniform higher
46: jets of classical half-plane solutions from compact image and initial gradient bounds.
47: The real boundary is included; no global extension or coefficient bound is assumed. -/
48: theorem exists_uniform_halfPlane_jets_of_local_data
49:     {Ω : Opens ℂ} {R : V ≃ₗᵢ[ℝ] V} (hR : Involutive R)
50:     (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) {U C : Set V}
51:     (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
52:     {A : ℕ → V → V →L[ℝ] V} {A₀ : V → V →L[ℝ] V} {u : ℕ → ℂ → V}
53:     (hA : ∀ n, ContDiffOn ℝ ∞ (A n) U) (hA₀ : ContDiffOn ℝ ∞ A₀ U)
54:     (hconv : ∀ k : ℕ, ∀ x ∈ U, TendstoContDiffAt ℝ k A A₀ atTop x)
55:     (hu : ∀ n, ContDiffOn ℝ 1 (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
56:     (hm : ∀ n, MapsTo (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) C)
57:     (hCR : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im},
58:       fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z I =
59:         A n (u n z) (fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z 1))
60:     (hsq : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, ∀ v,
61:       A n (u n z) (A n (u n z) v) = -v)
62:     (huR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → R (u n s) = u n s)
63:     (hAR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v,
64:       R (A n (u n s) v) = -A n (u n s) (R v))
65:     (hgrad : ∀ K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, IsCompact K →
66:       ∃ B, ∀ n, ∀ z ∈ K,
67:         ‖fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z‖ ≤ B)
68:     {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) :
69:     ∀ k : ℕ, ∃ B, ∀ n, ∀ z ∈ K,
70:       ‖iteratedFDerivWithin ℝ k (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z‖ ≤ B := by
71:   obtain ⟨B, B₀, hB, hB₀, heq, -, hc, -⟩ :=
72:     exists_uniform_smooth_cutoff_family hU hC hCU hA hA₀ hconv
73:   let S := (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}
74:   have hS : UniqueDiffOn ℝ S := by
75:     simpa only [inter_comm] using (uniqueDiffOn_setOfPred_le_im 0).inter Ω.isOpen
76:   have hBu (n : ℕ) (z : ℂ) (hz : z ∈ S) : B n (u n z) = A n (u n z) :=
77:     (heq _ (hm n hz)).self_of_nhds n
78:   have hBjoint (n : ℕ) : ContDiff ℝ ∞ (fun p : ℂ × V => B n p.2) :=
```

## JainFirst/Unconditional/DiscNonlinear/RetainedJointOriginalDiscWUniformFrames.lean

SHA256 e7a500562baeab5ff28d240abc9ac40d10d9b777c12a3bf6852203e2e072b76f

```lean
75:     Q.native.chart.SectionRealized (F.data aL) j.1 j.1 (trineArcBrane false) (trineArcBrane true)
76: 
77: /-- The paper's joint boundary-compatible uniform frame control for
78: the one registered W. No weighted right inverse of a PDE is asserted. -/
79: theorem RetainedJointOriginalDiscW.exists_joint_original_uniform_frames
80:     (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
81:     (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains) :
82:     Nonempty (RetainedJointOriginalUniformFrames W) := by
83:   classical
84:   obtain ⟨O⟩ := W.exists_ordinary_uniform_frame_packet hw
85:   obtain ⟨T⟩ := W.exists_trine_uniform_frame_packet hεL hπ hW
86:   obtain ⟨C⟩ := W.exists_joint_finite_physical_coefficient_packet hw hεL hπ hW
87:   let r := min (C.radius/2) (min O.radius T.radius)
88:   have hr : 0 < r := lt_min (half_pos C.radius_pos) (lt_min O.radius_pos T.radius_pos)
```

## JainFirst/Pairwise/TrineSemilinearTailJets.lean

SHA256 57dba823465e8f78c33007dcc9227498a0c72a97c630b7f7d26d745372c5690f

```lean
231: 
232: /-- With a fixed principal symbol, a common value scale alone propagates to
233: all derivatives. This strengthens the ordinary homogeneous window bootstrap
234: by deriving its initial derivative bound from the semilinear equation. The
235: index set may be arbitrary, so translated windows can be indexed by their
236: actual real strip heights. -/
237: theorem exists_halfPlane_jets_bound_of_scaled_values
238:     {ι : Type*} {Ω : Opens ℂ} {R : V ≃ₗᵢ[ℝ] V} (hR : Involutive R)
239:     (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
240:     {p : ℝ≥0} (hp : 2 < p)
241:     (A : V →L[ℝ] V) (hA₂ : A * A = -1)
242:     (hAR : ∀ v, R (A v) = -A (R v))
243:     (F : V → V) (hF : ContDiff ℝ ∞ F) (hF₀ : F 0 = 0)
244:     (a : ι → ℝ) (ha : ∀ n, 0 < a n) (ha₁ : ∀ n, a n ≤ 1)
245:     {u : ι → ℂ → V}
246:     (hu : ∀ n, IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ H)
247:       (fun _ _ ↦ A) (fun _ v ↦ F v) (u n))
248:     (hsmooth : ∀ n, ContDiffOn ℝ ∞ (u n) ((Ω : Set ℂ) ∩ H))
249:     (htrace : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → R (u n s) = u n s)
250:     {C : ℝ} (hC : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ H, ‖u n z‖ ≤ C * a n)
251:     {K : Set ℂ} (hKc : IsCompact K) (hKΩ : K ⊆ (Ω : Set ℂ) ∩ H) (k : ℕ) :
252:     ∃ B ≥ (0 : ℝ), ∀ n, ∀ z ∈ K,
253:       ‖iteratedFDerivWithin ℝ k (u n) ((Ω : Set ℂ) ∩ H) z‖ ≤ B * a n := by
254:   by_contra! h
255:   choose s z hz hbad using fun n : ℕ ↦ h n (Nat.cast_nonneg n)
256:   let v : ℕ → ℂ → V := fun n ↦ (a (s n))⁻¹ • u (s n)
257:   have hscale (n : ℕ) (z : ℂ) : a (s n) • v n z = u (s n) z := by
258:     simp [v, smul_smul, (ha (s n)).ne']
259:   obtain ⟨hη, hBη⟩ := normalizedForce_smooth_and_uniform F hF hF₀
```
