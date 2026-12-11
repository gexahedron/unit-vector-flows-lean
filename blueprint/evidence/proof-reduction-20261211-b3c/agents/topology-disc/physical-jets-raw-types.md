## JainFirst/Unconditional/ContinuationJets/C0GradientNormalized.lean

SHA256 abf1c2a4b1e1de1af5c810e4727b8b3024b76679ff8971b18b4aa5d175fb0f56

```lean
43: omit [FiniteDimensional ℝ W] in
44: /-- The actual normalized whole-plane graph cannot occur in a locally
45: uniformly convergent sequence. Only its original local source window is used. -/
46: theorem not_normalized_plane_of_locallyUniformly
47:     {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
48:     (J : SmoothAlmostComplexStructure I M)
49:     {w : ℕ → ℂ → M} {v₀ : ℂ → M} {z₀ : ℂ}
50:     (hz₀ : z₀ ∈ complexStrip)
51:     (hw : ∀ n, ContMDiffOn IC I ∞ (w n) (complexStrip ∩ ball z₀ 1))
52:     (hCR : ∀ n z, z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1 →
53:       mfderiv IC I (w n) z Complex.I = J (w n z) (mfderiv IC I (w n) z (1 : ℂ)))
54:     {K : Set M} (hK : IsCompact K)
55:     (hConf : ∀ n, MapsTo (w n) (complexStrip ∩ ball z₀ 1) K)
56:     (hv₀ : ContinuousOn v₀ (complexStrip ∩ ball z₀ 1))
57:     (hval : TendstoLocallyUniformlyOn w v₀ atTop (complexStrip ∩ ball z₀ 1))
58:     {c : ℕ → ℂ} {ε R : ℕ → ℝ}
59:     (hc : Tendsto c atTop (𝓝 z₀))
60:     (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
61:     (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
62:     (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
63:     (hR : Tendsto R atTop atTop)
64:     (hShrink : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0))
65:     (hScale : ∀ᶠ n in atTop,
66:       ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip (c n)‖ = 1 ∧
67:       ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
68:         ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip y‖ ≤ 2) : False := by
69:   obtain ⟨σ, v, hσ, -, -, hNorm, -, hValues, -, -⟩ :=
70:     exists_smooth_plane_graph_limit_of_normalized he he' J hw hCR hK hConf
71:       hc hb ht hε hε₀ hR hShrink hScale
72:   have hz : z₀ ∈ complexStrip ∩ ball z₀ 1 := ⟨hz₀, mem_ball_self one_pos⟩
73:   have hg (z : ℂ) (_hz : z ∈ (univ : Set ℂ)) :
74:       Tendsto (fun n ↦ StableExtraction.planeRescale (c (σ n)) (ε (σ n)) z)
```

```lean
98: /-- The same exclusion includes both boundary edges and a zero limiting
99: rescaled distance to the edge. The normalized derivative is taken within the
100: closed half-plane, so no extension through a boundary is assumed. -/
101: theorem not_normalized_halfPlane_of_locallyUniformly
102:     {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
103:     {form : SmoothTwoForm I M} {hω : form.IsNondegenerate}
104:     {j : N → M} (hL : hω.IsLagrangianEmbedding I' j) (hC : IsClosed (range j))
105:     (J : SmoothAlmostComplexStructure I M) (hTame : form.Tames J)
106:     (upper : Bool) {w : ℕ → ℂ → M} {v₀ : ℂ → M} {z₀ : ℂ}
107:     (hw : ∀ n, ContMDiffOn IC I ∞ (w n) (complexStrip ∩ ball z₀ 1))
108:     (hCR : ∀ n z, z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1 →
109:       mfderiv IC I (w n) z Complex.I = J (w n z) (mfderiv IC I (w n) z (1 : ℂ)))
110:     (hTrace : ∀ n z, z ∈ complexStrip ∩ ball z₀ 1 →
111:       z.im = (if upper then 1 else 0) → w n z ∈ range j)
112:     {K : Set M} (hK : IsCompact K)
113:     (hConf : ∀ n, MapsTo (w n) (complexStrip ∩ ball z₀ 1) K)
114:     (hv₀ : ContinuousOn v₀ (complexStrip ∩ ball z₀ 1))
115:     (hval : TendstoLocallyUniformlyOn w v₀ atTop (complexStrip ∩ ball z₀ 1))
116:     {c : ℕ → ℂ} {ε R : ℕ → ℝ}
117:     (hcS : ∀ n, c n ∈ complexStrip) (hc : Tendsto c atTop (𝓝 z₀))
118:     (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
119:     (hR : Tendsto R atTop atTop)
120:     (hShrink : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0))
121:     {b : ℝ} (hb : 0 ≤ b)
122:     (hGap : Tendsto (fun n ↦ (if upper then 1 - (c n).im else (c n).im) / ε n)
123:       atTop (𝓝 b))
124:     (hScale : ∀ᶠ n in atTop,
125:       ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip (c n)‖ = 1 ∧
126:       ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
127:         ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip y‖ ≤ 2) : False := by
128:   have hz₀ : z₀.im = if upper then 1 else 0 := by
129:     cases upper
130:     · exact im_eq_zero_of_finite_lower_distance hc hε hε₀ hGap
```

## JainFirst/Unconditional/ContinuationJets/C0Gradient.lean

SHA256 a27ccf920f0edc03d1cf56b912d691f898571b564e1bdec658c81c5b96537330

```lean
45: /-- The actual normalized graph has neither a plane nor either signed
46: half-plane rescaling when the original maps converge locally uniformly. -/
47: theorem not_normalized_graph_of_locallyUniformly
48:     {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
49:     (hj₀ : hω.IsLagrangianEmbedding I₀ j₀) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
50:     (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
51:     (J : SmoothAlmostComplexStructure I M) (hTame : form.Tames J)
52:     {w : ℕ → ℂ → M} {v₀ : ℂ → M} {z₀ : ℂ}
53:     (hw : ∀ n, ContMDiffOn IC I ∞ (w n) (complexStrip ∩ ball z₀ 1))
54:     (hCR : ∀ n z, z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1 →
55:       mfderiv IC I (w n) z Complex.I = J (w n z) (mfderiv IC I (w n) z (1 : ℂ)))
56:     (hTrace₀ : ∀ n z, z ∈ complexStrip ∩ ball z₀ 1 → z.im = 0 → w n z ∈ range j₀)
57:     (hTrace₁ : ∀ n z, z ∈ complexStrip ∩ ball z₀ 1 → z.im = 1 → w n z ∈ range j₁)
58:     {K : Set M} (hK : IsCompact K)
59:     (hConf : ∀ n, MapsTo (w n) (complexStrip ∩ ball z₀ 1) K)
60:     (hv₀ : ContinuousOn v₀ (complexStrip ∩ ball z₀ 1))
61:     (hval : TendstoLocallyUniformlyOn w v₀ atTop (complexStrip ∩ ball z₀ 1))
62:     {c : ℕ → ℂ} {ε R : ℕ → ℝ}
63:     (hcS : ∀ n, c n ∈ complexStrip) (hc : Tendsto c atTop (𝓝 z₀))
64:     (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
65:     (hR : Tendsto R atTop atTop)
66:     (hShrink : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0))
67:     (hScale : ∀ᶠ n in atTop,
68:       ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip (c n)‖ = 1 ∧
69:       ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
70:         ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip y‖ ≤ 2) : False := by
71:   have hz₀ : z₀ ∈ complexStrip :=
72:     isClosed_complexStrip.mem_of_tendsto hc (Eventually.of_forall hcS)
73:   obtain ⟨σ, hσ, hp | hl | ht⟩ := exists_strip_rescaling_trichotomy hcS hε hε₀
74:   · exact not_normalized_plane_of_locallyUniformly he he' J hz₀
75:       (fun n ↦ hw (σ n)) (fun n ↦ hCR (σ n)) hK (fun n ↦ hConf (σ n)) hv₀
76:       (hval.comp_tendsto hσ.tendsto_atTop) (hc.comp hσ.tendsto_atTop) hp.1 hp.2
77:       (fun n ↦ hε (σ n)) (hε₀.comp hσ.tendsto_atTop) (hR.comp hσ.tendsto_atTop)
78:       (hShrink.comp hσ.tendsto_atTop) (hσ.tendsto_atTop.eventually hScale)
79:   · obtain ⟨b, hb, hGap, -⟩ := hl
80:     exact not_normalized_halfPlane_of_locallyUniformly he he' hj₀ hc₀ J hTame false
81:       (fun n ↦ hw (σ n)) (fun n ↦ hCR (σ n)) (fun n ↦ hTrace₀ (σ n))
82:       hK (fun n ↦ hConf (σ n)) hv₀ (hval.comp_tendsto hσ.tendsto_atTop)
83:       (fun n ↦ hcS (σ n)) (hc.comp hσ.tendsto_atTop) (fun n ↦ hε (σ n))
84:       (hε₀.comp hσ.tendsto_atTop) (hR.comp hσ.tendsto_atTop)
85:       (hShrink.comp hσ.tendsto_atTop) hb hGap (hσ.tendsto_atTop.eventually hScale)
86:   · obtain ⟨b, hb, hGap, -⟩ := ht
87:     exact not_normalized_halfPlane_of_locallyUniformly he he' hj₁ hc₁ J hTame true
88:       (fun n ↦ hw (σ n)) (fun n ↦ hCR (σ n)) (fun n ↦ hTrace₁ (σ n))
89:       hK (fun n ↦ hConf (σ n)) hv₀ (hval.comp_tendsto hσ.tendsto_atTop)
90:       (fun n ↦ hcS (σ n)) (hc.comp hσ.tendsto_atTop) (fun n ↦ hε (σ n))
91:       (hε₀.comp hσ.tendsto_atTop) (hR.comp hσ.tendsto_atTop)
92:       (hShrink.comp hσ.tendsto_atTop) hb hGap (hσ.tendsto_atTop.eventually hScale)
```

## JainFirst/Unconditional/ContinuationJets/C0SmoothOpen.lean

SHA256 185bf6c1be63bc79a3a5d4fd4d1cfb95643d7711244486e26260bb3064a3c55b

```lean
70: /-- On one fixed window, eventually exact original graph equations and
71: traces, value convergence and compact-local first-gradient bounds imply all
72: closed-strip chart jets of the original physical readout, on the full sequence. -/
73: theorem open_graph_window_smooth_readback_eventually
74:     {Ω : SmoothTwoForm I M} (hΩ : Ω.IsNondegenerate)
75:     (J : SmoothAlmostComplexStructure I M) (U : Opens M) (base : U)
76:     (hTame : SmoothTwoForm.Tames (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val Ω : SmoothTwoForm I U)
77:       (restrictGraphStructure J U))
78:     {j₀ : N₀ → M} {j₁ : N₁ → M} (hj₀ : hΩ.IsLagrangianEmbedding I₀ j₀)
79:     (hj₁ : hΩ.IsLagrangianEmbedding I₁ j₁) (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
80:     {e : M → Y} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, Y) ∞ e)
81:     {P : M → N} (hP : ContMDiff I I' ∞ P)
82:     {u : ℕ → R2 → M} {v : R2 → M} {V : Set R2} (hV : IsOpen V)
83:     (hu : ∀ n, ContMDiffOn IR I ∞ (u n) (closedStrip ∩ V))
84:     (hv : ContinuousOn v (closedStrip ∩ V))
85:     (hU : ∀ n, MapsTo (u n) (closedStrip ∩ V) U)
86:     (hvU : MapsTo v (closedStrip ∩ V) U)
87:     (hval : TendstoLocallyUniformlyOn u v atTop (closedStrip ∩ V))
88:     (hEquations : ∀ᶠ n in atTop,
89:       (∀ z ∈ openStrip ∩ V, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
90:         (J.almostComplexStructureAt (u n z)) (mfderiv IR I (u n) z).toLinearMap) ∧
91:       (∀ z ∈ (closedStrip ∩ V), z.2 = 0 → u n z ∈ range j₀) ∧
92:       (∀ z ∈ (closedStrip ∩ V), z.2 = 1 → u n z ∈ range j₁))
93:     (hgrad : ∀ Q, IsCompact Q → Q ⊆ complexStrip ∩ L ⁻¹' V → ∃ C, ∀ n, ∀ z ∈ Q,
94:       ‖fderivWithin ℝ (e ∘ u n ∘ L) complexStrip z‖ ≤ C) :
95:     ContMDiffOn IC I' ∞ (P ∘ v ∘ L) (complexStrip ∩ L ⁻¹' V) ∧
96:     ∀ (p : N) (k : ℕ), TendstoLocallyUniformlyOn
97:       (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I' p ∘ P ∘ u n ∘ L) complexStrip)
98:       (iteratedFDerivWithin ℝ k (extChartAt I' p ∘ P ∘ v ∘ L) complexStrip) atTop
99:       ((complexStrip ∩ L ⁻¹' V) ∩ (P ∘ v ∘ L) ⁻¹' (extChartAt I' p).source) := by
100:   let Vc := L ⁻¹' V
101:   have hVc : IsOpen Vc := hV.preimage Complex.equivRealProdCLM.continuous
102:   let S := complexStrip ∩ Vc
103:   have hMap : MapsTo L S (closedStrip ∩ V) := fun _ hz ↦ ⟨hz.1,hz.2⟩
104:   let w (n : ℕ) := openGraphLift U base (u n) ∘ L
```

## JainFirst/Unconditional/ContinuationJets/C0GradientOpen.lean

SHA256 a97d94b07bd8b69b15e1819eb3f40d6a72042c56900babc9295486bbdeb71ba5

```lean
93: /-- The locally tame open graph, with its actual original embedding and
94: labels, excludes every normalized derivative blow-up of a value-convergent
95: sequence. The local lift is used only inside the original unit window. -/
96: theorem not_normalized_open_graph_of_locallyUniformly
97:     {Ω : SmoothTwoForm I M} (hΩ : Ω.IsNondegenerate)
98:     (J : SmoothAlmostComplexStructure I M) (U : Opens M) (base : U)
99:     (hTame : SmoothTwoForm.Tames
100:       (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val Ω : SmoothTwoForm I U)
101:       (restrictGraphStructure J U))
102:     {j₀ : N₀ → M} {j₁ : N₁ → M}
103:     (hj₀ : hΩ.IsLagrangianEmbedding I₀ j₀) (hj₁ : hΩ.IsLagrangianEmbedding I₁ j₁)
104:     (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
105:     {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
106:     {w : ℕ → ℂ → M} {v₀ : ℂ → M} {z₀ : ℂ}
107:     (hw : ∀ n, ContMDiffOn IC I ∞ (w n) (complexStrip ∩ ball z₀ 1))
108:     (hCR : ∀ n z, z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1 →
109:       mfderiv IC I (w n) z Complex.I = J (w n z) (mfderiv IC I (w n) z (1 : ℂ)))
110:     (hTrace₀ : ∀ n z, z ∈ complexStrip ∩ ball z₀ 1 → z.im = 0 → w n z ∈ range j₀)
111:     (hTrace₁ : ∀ n z, z ∈ complexStrip ∩ ball z₀ 1 → z.im = 1 → w n z ∈ range j₁)
112:     {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
113:     (hConf : ∀ n, MapsTo (w n) (complexStrip ∩ ball z₀ 1) K)
114:     (hvU : MapsTo v₀ (complexStrip ∩ ball z₀ 1) U)
115:     (hv₀ : ContinuousOn v₀ (complexStrip ∩ ball z₀ 1))
116:     (hval : TendstoLocallyUniformlyOn w v₀ atTop (complexStrip ∩ ball z₀ 1))
117:     {c : ℕ → ℂ} {ε R : ℕ → ℝ}
118:     (hcS : ∀ n, c n ∈ complexStrip) (hc : Tendsto c atTop (𝓝 z₀))
119:     (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
120:     (hR : Tendsto R atTop atTop)
121:     (hShrink : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0))
122:     (hScale : ∀ᶠ n in atTop,
123:       ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip (c n)‖ = 1 ∧
124:       ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
125:         ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip y‖ ≤ 2) : False := by
```

```lean
185:         exact hq
186:       · intro hx
187:         exact ⟨⟨x, hKU hx⟩, hx, rfl⟩
188:     exact heq.symm ▸ hK
189:   have hConfU (n : ℕ) : MapsTo (wU n) S KU := by
190:     intro z hz
191:     change (wU n z : M) ∈ K
192:     rw [hread n z hz]
193:     exact hConf n hz
194:   have hDer (n : ℕ) (z : ℂ) (hz : z ∈ S) :
195:       fderivWithin ℝ (eU ∘ wU n) complexStrip z =
196:         fderivWithin ℝ (e ∘ w n) complexStrip z := by
197:     have heq : eU ∘ wU n =ᶠ[𝓝[complexStrip] z] e ∘ w n := by
198:       filter_upwards [self_mem_nhdsWithin,
199:         nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz.2)] with q hq hqB
200:       exact congrArg e (hread n q ⟨hq, hqB⟩)
201:     exact heq.fderivWithin_eq (heq.eq_of_nhdsWithin hz.1)
202:   have hScaleU : ∀ᶠ n in atTop,
203:       ε n * ‖fderivWithin ℝ (eU ∘ wU n) complexStrip (c n)‖ = 1 ∧
204:       ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
205:         ε n * ‖fderivWithin ℝ (eU ∘ wU n) complexStrip y‖ ≤ 2 := by
206:     filter_upwards [hScale, hc.eventually (ball_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1 / 2)),
207:       hShrink.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hcn hsn
208:     have hcB : c n ∈ ball z₀ 1 := ball_subset_ball (by norm_num) hcn
209:     refine ⟨by rw [hDer n (c n) ⟨hcS n, hcB⟩]; exact hn.1, ?_⟩
210:     intro y hy hyd
211:     have hyB : y ∈ ball z₀ 1 := by
212:       have hh := dist_triangle y (c n) z₀
213:       rw [dist_comm y (c n)] at hh
214:       change dist y z₀ < 1
215:       have hcn' : dist (c n) z₀ < 1 / 2 := hcn
216:       linarith
217:     rw [hDer n y ⟨hy, hyB⟩]
218:     exact hn.2 y hy hyd
219:   exact not_normalized_graph_of_locallyUniformly heU.isEmbedding heU'
220:     hL₀ hL₁ hcU₀ hcU₁ (restrictGraphStructure J U) hTame hwU hEqU hTr₀ hTr₁
221:     hCompactU hConfU hvCont hValues hcS hc hε hε₀ hR hShrink hScaleU
222: 
223: end JainFirst.Unconditional.ContinuationJets
```

## JainFirst/Unconditional/ContinuationJets/CompactValues.lean

SHA256 80c543e85cb8c9f47ff442da9416b73b209351c844112415cc902141bb814391

```lean
50: /-- Local uniform convergence on a source set gives one compact target
51: containing all sequence and limit values on each compact subwindow.
52: This applies equally to windows meeting the boundary of a closed strip. -/
53: theorem exists_compact_target_of_locallyUniformlyOn
54:     {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
55:     {S A : Set X} (hA : IsCompact A) (hAS : A ⊆ S)
56:     {w : ℕ → X → Y} {v : X → Y}
57:     (hw : ∀ n, ContinuousOn (w n) S) (hv : ContinuousOn v S)
58:     (hlim : TendstoLocallyUniformlyOn w v atTop S) :
59:     ∃ K : Set Y, IsCompact K ∧ (∀ n, MapsTo (w n) A K) ∧ MapsTo v A K := by
60:   exact exists_compact_target_of_uniform_convergence_on_compact hA
61:     (fun n => (hw n).mono hAS) (hv.mono hAS)
62:     ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hA).1 (hlim.mono hAS))
63: 
64: end JainFirst.Unconditional.ContinuationJets
```

## JainFirst/Unconditional/ContinuationCentralSmallEnergy/CompactGraphTame.lean

SHA256 d1379db2b8499b979163fe4e5b621d2d3578372ced09f7f82489b6607782869a

```lean
55:   have hx (p : R2 × M) :
56:       ∃ (C : ℝ) (hC : 0 < C), p ∈ graphTameLocus ((graphPlaneForm C hC.ne').prod form) J := by
57:     let A : R2 × E →L[ℝ] R2 × E := J.toEndomorphism p
58:     let B : E →L[ℝ] E →L[ℝ] ℝ := (form.bilinFormAt p.2).toContinuousBilinearMap
59:     have hv : ∀ v : E, v ≠ 0 → 0 < B v (A (0,v)).2 := by
60:       intro v hv
61:       exact (SmoothForm.bilinFormAt_apply form p.2 v (J p (0,v)).2).symm ▸ hV p v hv
62:     obtain ⟨C, hC, hp⟩ := exists_base_area_tames_triangular A B (hH p) hv
63:     refine ⟨C,hC,?_⟩
64:     intro v hv
65:     rw [graphProductForm_eval]
66:     exact (SmoothForm.bilinFormAt_apply form p.2 v.2 (J p v).2) ▸ hp v hv
67:   choose C hC hpt using hx
68:   let O := fun p ↦ graphTameLocus ((graphPlaneForm (C p) (hC p).ne').prod form) J
```

## JainFirst/Unconditional/ContinuationCentralSmallEnergy/GraphProductLabels.lean

SHA256 caa9c344169c7ae44591a0c2099097db6bcb401ec2c01403f7e247a754536a51

```lean
23:   {form : SmoothTwoForm I M}
24: 
25: theorem graphProductLabel_isLagrangian (C : ℝ) (hC : C ≠ 0) (t : ℝ)
26:     (hf : form.IsNondegenerate) {j : N → M} (hj : hf.IsLagrangianEmbedding I' j) :
27:     ((graphPlane_nondegenerate C hC).prod hf).IsLagrangianEmbedding (𝓘(ℝ).prod I')
28:       (Prod.map (graphBoundaryLine t) j) :=
29:   (graphBoundaryLine_lagrangian C hC t).prodMap hj
30: 
31: omit [IsManifold I ∞ M] [IsManifold I' ∞ N] [TopologicalSpace M] [TopologicalSpace N] in
32: theorem graphProductLabel_range (t : ℝ) (j : N → M) :
33:     range (Prod.map (graphBoundaryLine t) j) =
34:       {q : ℝ × ℝ | q.2 = t} ×ˢ range j := by
35:   rw [range_prodMap, graphBoundaryLine_range]
36: 
37: omit [IsManifold I ∞ M] [IsManifold I' ∞ N] [TopologicalSpace N] in
38: theorem graphProductLabel_closed (t : ℝ) {j : N → M} (hj : IsClosed (range j)) :
39:     IsClosed (range (Prod.map (graphBoundaryLine t) j)) := by
40:   rw [range_prodMap]
41:   exact (graphBoundaryLine_closed t).prod hj
42: 
43: end JainFirst.Unconditional.ContinuationCentralSmallEnergy
44: 
45: /-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.graphProductLabel_isLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
46: #guard_msgs (whitespace := lax) in
```

## JainFirst/Unconditional/ContinuationCentralSmallEnergy/OpenGraphLabels.lean

SHA256 e26bbe2501f2cb16f519c1c8f2f6890534b25e486dda75c044343058ca44d4a0

```lean
43: omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
44: theorem openGraphLabel_range (U : Opens M) {j : N → M} (hj : Continuous j) :
45:     range (openGraphLabel U hj) = Subtype.val ⁻¹' range j := by
46:   ext y
47:   constructor
48:   · rintro ⟨x,rfl⟩
49:     exact ⟨x,rfl⟩
50:   · rintro ⟨x,hxy⟩
51:     have hx : j x ∈ U := hxy ▸ y.property
52:     exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
53: 
54: omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
55: theorem openGraphLabel_closed (U : Opens M) {j : N → M} (hj : Continuous j)
56:     (hclosed : IsClosed (range j)) : IsClosed (range (openGraphLabel U hj)) := by
57:   rw [openGraphLabel_range]
58:   exact hclosed.preimage continuous_subtype_val
59: 
60: end JainFirst.Unconditional.ContinuationCentralSmallEnergy
61: 
62: /-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.openGraphLabel_isLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
63: #guard_msgs (whitespace := lax) in
64: #print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.openGraphLabel_isLagrangian
```

## JainFirst/Unconditional/ContinuationCentralSmallEnergy/FixedPhysicalGraphEnergy.lean

SHA256 d259a6876a72e8765bb207132311cd0d5bf3ab0304441069702fec35f7d43345

```lean
29: def fixedPhysicalGraph (u : R2 → M) : R2 → R2 × M := fun q ↦ (q,u q)
30: 
31: theorem physicalGraph_horizontal (hf : form.IsNondegenerate) (D : ContinuationData form)
32:     (p : R2 × M) (v : TangentSpace Ig p) :
33:     (continuationPhysicalGraphACS hf D p v).1 = (-v.1.2,v.1.1) := by
34:   change (physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
35:     D.complexStructure _ p (v.1,v.2)).1 = _
36:   erw [physicalGraphEndomorphism_apply, AlmostComplexStructure.constSmooth_apply,
37:     AlmostComplexStructure.product_apply]
38: 
39: theorem physicalGraph_vertical_tame (hf : form.IsNondegenerate) (D : ContinuationData form)
40:     (p : R2 × M) (v : TangentSpace I p.2) (hv : v ≠ 0) :
41:     0 < form.eval₂ p.2 v (continuationPhysicalGraphACS hf D p (0,v)).2 := by
42:   have h := D.tame p.1 p.2 v hv
43:   change _ < form.eval₂ p.2 v (physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
44:     D.complexStructure _ p (0,v)).2
45:   erw [physicalGraphEndomorphism_apply]
46:   have hz1 : (0 : R2).1 = 0 := rfl
47:   have hz2 : (0 : R2).2 = 0 := rfl
48:   simp only [AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.product_apply,
49:     hz1, hz2, neg_zero, zero_smul, add_zero]
50:   erw [sub_zero]
51:   exact h
52: 
```

## JainFirst/Unconditional/ContinuationJets/EndpointEquation.lean

SHA256 74d3b31c6bae2fc3f34d1e488ba0f6757048de0c4d6621d37a33e6d0797a359d

```lean
53: theorem shifted_endpoint_graph_equation (hf : form.IsNondegenerate)
54:     (u : ContinuationStrip D lower upper input output)
55:     {A : Set ℝ} (hD : D.ExactOnStripData P A) (a : ℝ)
56:     {z : R2} (hz : z ∈ openStrip) (hza : z.1 + a ∈ A) :
57:     IsComplexLinearMap (AlmostComplexStructure.product ℝ)
58:       ((continuationPhysicalGraphACS hf (ContinuationData.ofStripData P)).almostComplexStructureAt
59:         (fixedPhysicalGraph (stripMap (compactStripShift a u.map)) z))
60:       (mfderiv Ib Ig (fixedPhysicalGraph (stripMap (compactStripShift a u.map))) z).toLinearMap := by
61:   let m := compactStripShift a u.map
62:   have hO : IsOpen (openStrip : Set R2) := isOpen_Ioo.preimage continuous_snd
63:   have hsub : (openStrip : Set R2) ⊆ closedStrip := fun _ h ↦ ⟨h.1.le, h.2.le⟩
64:   have hu : MDifferentiableAt Ib I (stripMap m) z :=
65:     ((u.compactStripShift_smooth a) z (hsub hz)).mdifferentiableWithinAt
66:       (by simp) |>.mdifferentiableAt
67:         (Filter.mem_of_superset (hO.mem_nhds hz) hsub)
68:   have hg (v : R2) :
69:       (mfderiv Ib Ig (fixedPhysicalGraph (stripMap m)) z v : R2 × E) =
70:         (v, (mfderiv Ib I (stripMap m) z v : E)) :=
71:     fixedPhysicalGraph_mfderiv hu v
72:   have heq : stripTimeDerivative P m z =
73:       P.complexStructure.tangentEndomorphism (z.2, stripMap m z)
74:         (mfderiv Ib I (stripMap m) z (1, 0)) := by
75:     have h := eq_neg_of_add_eq_zero_left (u.compactStripShift_equation_onEnd hD a z hz hza)
76:     rw [h, map_neg, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply, neg_neg]
77:   rw [isComplexLinearMap_stdComplexLine_iff]
78:   simp only [ContinuousLinearMap.coe_coe, stdComplexLineReal_eq, stdComplexLineImag_eq,
79:     SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
80:   let B := (continuationPhysicalGraphACS hf (ContinuationData.ofStripData P)).toEndomorphism
81:     (z, stripMap m z)
82:   refine (hg (0, 1)).trans (?_ : _ = B _)
83:   refine Eq.trans ?_ (congrArg B (hg (1, 0)).symm)
84:   change _ = physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
85:     (ContinuationData.ofStripData P).complexStructure _ (z, stripMap m z) _
86:   rw [physicalGraphEndomorphism_apply]
87:   simp only [AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.product_apply,
88:     neg_zero, zero_smul, sub_zero, one_smul]
89:   refine Prod.ext rfl ?_
90:   rw [← sub_eq_iff_eq_add]
91:   simpa only [ContinuationData.ofStripData,
92:     ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
93:     ContMDiffAlmostComplexStructureFamily.comp,
94:     ContMDiffAlmostComplexStructureFamily.ofContMDiff,
95:     ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk, stripTimeDerivative] using heq
```

## JainFirst/Native/NativeDiscFacePreglueTrineFibre.lean

SHA256 708b859eea3f084dabef65a992ff3e75eb208832505cfe6adbee597619b429c2

```lean
99: 
100: /-- Every finite strip point reads the same representative in the original flow. -/
101: theorem trineFibrePreglue_stripMap (b : TrineFaceFibre F a x upper)
102:     (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
103:     EqOn (stripMap (trineFibrePreglue b node hε))
104:       (physicalMap (fibreDisc b) node ε) closedStrip :=
105:   fibrePreglue_stripMap hσ b node hε
106: 
107: /-- The same native-square map is smooth on the closed physical strip, has
```

```lean
133: 
134: /-- The same datum's inverse flow reads the fixed original marked representative. -/
135: theorem trineFibrePreglue_reverseFlow (b : TrineFaceFibre F a x upper)
136:     (node : ℝ) {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
137:     chordFlow (F.data a) p.2 (sideTime upper)
138:       (stripMap (trineFibrePreglue b node hε) p) =
139:         (fibreRepresentative b).map.val
140:           (((fibreRepresentative b).mark 0 : ℂ) * discCoordinate upper node ε p) :=
141:   fibrePreglue_reverseFlow hσ b node hε hp
142: 
143: /-- Every valid core window recovers that same original disc exactly after the
144: prescribed rescaling and the original inverse flow. -/
145: theorem trineFibrePreglue_rescaled_core (b : TrineFaceFibre F a x upper)
146:     (node : ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ upperHalfPlane)
147:     (hcore : ‖(ε : ℂ) * z‖ ≤ 1 / 8) :
148:     chordFlow (F.data a) (rescaledPoint upper node ε z).2 (sideTime upper)
149:       (stripMap (trineFibrePreglue b node hε) (rescaledPoint upper node ε z)) =
150:         (fibreRepresentative b).map.val
151:           (((fibreRepresentative b).mark 0 : ℂ) * standardCayley z) :=
152:   fibrePreglue_rescaled_core hσ b node hε hz hcore
153: 
154: end JainFirst.NativeDiscFacePreglue
```

## JainFirst/Unconditional/DiscNonlinear/RetainedJointOriginalDiscWMeasuredValueControl.lean

SHA256 c2241cbd80a4b8b9006f12b8a57100dbacc0dc9beaeebabcd1c0bdb8a6baf13f

```lean
60: continuous representative, and every value of its actual physical
61: reader, simultaneously on both original face families. -/
62: theorem RetainedJointOriginalDiscW.exists_actual_uniform_measured_value_bound
63:     (W : RetainedJointOriginalDiscW P δ) (hδ : 0 ≤ δ) :
64:     ∃ C > (0:ℝ),
65:       (∀ (j : OTag) (node ε : ℝ) (hε : 0 < ε),
66:         let Q := W.ordinaryMeasured j.1 j.2 node ε hε
67:         ∀ (d : FaceConformalW1p j.2.2.1 node ε δ Q.native.chart.planes),
68:           ‖Q.physicalValue d‖ ≤ C*‖d‖ ∧ ∀ z : ℝ × ℝ, ‖Q.readValue d z‖ ≤ C*‖d‖) ∧
69:       (∀ (j : TTag) (node ε : ℝ) (hε : 0 < ε),
70:         let Q := W.trineMeasured j.1 j.2.1 j.2.2 node ε hε
71:         ∀ (d : FaceConformalW1p j.2.1 node ε δ Q.native.chart.planes),
72:           ‖Q.physicalValue d‖ ≤ C*‖d‖ ∧ ∀ z : ℝ × ℝ, ‖Q.readValue d z‖ ≤ C*‖d‖) := by
73:   obtain ⟨C,hC,hO,hT⟩ := W.exists_actual_uniform_measured_physicalValue_norm hδ
```

## JainFirst/Unconditional/DiscNonlinear/CompletedTrineFaceWAmbientBiLipschitzLiteral.lean

SHA256 590650dc7f8faba151443bcf2a4eb02ee079348bfe007bcb2ca33b89492c8e80

```lean
40: 
41: /-- Two points in a physical fibre ball are compared by the original
42: ambient inclusion of their actual W tube values, in both directions. -/
43: def TrinePhysicalFibreDifferenceBound (c : Carrier) (ρ C : ℝ) : Prop :=
44:   ∀ (node ε : ℝ) (hε : 0 < ε),
45:     let Q := W.trineMeasured c.1 c.2.1 c.2.2 node ε hε
46:     ∀ z ∈ Floer.closedStrip, ∀ v ∈ ball (0 : Fibre) ρ, ∀ w ∈ ball (0 : Fibre) ρ,
47:       ‖trineSpatialInclusion (Q.native.tube.tube (z,w)) -
48:         trineSpatialInclusion (Q.native.tube.tube (z,v))‖ ≤ C*‖w-v‖ ∧
49:       ‖w-v‖ ≤ C*‖trineSpatialInclusion (Q.native.tube.tube (z,w)) -
50:         trineSpatialInclusion (Q.native.tube.tube (z,v))‖
51: 
52: theorem exists_actual_trine_uniform_physical_fibre_difference_bound
53:     (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains) :
54:     ∃ ρ > (0:ℝ), ρ ≤ W.radius/2 ∧ ∃ C > (0:ℝ),
55:       ∀ c : Carrier, W.TrinePhysicalFibreDifferenceBound c ρ C := by
56:   classical
57:   have h (c : Carrier) : ∃ ρ > (0:ℝ), ∃ C > (0:ℝ), W.TrinePhysicalFibreDifferenceBound c ρ C := by
58:     obtain ⟨K,U,hK,hU,hKU,hDom⟩ := hW.2 c.1
```

## JainFirst/Native/NativeDiscFacePreglueConvergence.lean

SHA256 873190b33cd2d3fa0722646984f0920344d9f3d8fe3862c5bc0a375c46977715

```lean
124: theorem physicalMap_tendstoUniformlyOn (hω : form.IsNondegenerate)
125:     (d : AttachedDisc x upper) (node : ℝ)
126:     {region : Set (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
127:     (hregion : region ⊆ closedStrip)
128:     (haway : ∀ p ∈ region, r ≤ ‖sideCoordinate upper node p‖) :
129:     TendstoUniformlyOn (fun ε ↦ physicalMap d node ε)
130:       (fun p ↦ x.val (chordParameter p.2)) (𝓝[>] (0 : ℝ)) region := by
131:   let F : ℝ × M → M := fun q ↦ chordFlow A (sideTime upper) q.1 q.2
132:   have hF : Continuous F :=
133:     (chordFlow_contMDiff A hω).continuous.comp
```

```lean
158: theorem fibrePreglue_tendstoUniformlyOn {ι : Type*}
159:     (hω : form.IsNondegenerate) {J : SmoothAlmostComplexStructure I M}
160:     {μ : DiscClass (sideBrane L₀ L₁ upper) → ℤ}
161:     (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper)) (node : ℝ)
162:     (l : Filter ι) (scale : ι → ℝ) (hscale : ∀ i, 0 < scale i)
163:     (hscale₀ : Tendsto scale l (𝓝 (0 : ℝ)))
164:     {region : Set (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
165:     (hregion : region ⊆ closedStrip)
166:     (haway : ∀ p ∈ region, r ≤ ‖sideCoordinate upper node p‖) :
167:     TendstoUniformlyOn (fun i ↦ stripMap (fibrePreglue hω a node (hscale i)))
168:       (fun p ↦ x.val (chordParameter p.2)) l region := by
```

## JainFirst/StripCompactnessRescaling.lean

SHA256 8d00d3732c7b7f27f4c30e4d25c9ed882b754575a745ebd87d7c488c69669ea4

```lean
35: theorem exists_normalized_strip_scales
36:     {ϕ : ℕ → ℂ → ℝ} (hϕ : ∀ n, ContinuousOn (ϕ n) complexStrip)
37:     (hϕ₀ : ∀ n z, z ∈ complexStrip → 0 ≤ ϕ n z)
38:     {z : ℕ → ℂ} {z₀ : ℂ} (hz : ∀ n, z n ∈ complexStrip)
39:     (hz₀ : z₀ ∈ complexStrip) (hlim : Tendsto z atTop (𝓝 z₀))
40:     (hblow : Tendsto (fun n ↦ ϕ n (z n)) atTop atTop) :
41:     ∃ (c : ℕ → ℂ) (ε R : ℕ → ℝ),
42:       (∀ n, c n ∈ complexStrip) ∧ (∀ n, 0 < ε n) ∧
43:       Tendsto c atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
44:       Tendsto R atTop atTop ∧ Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0) ∧
45:       ∀ᶠ n in atTop, ε n * ϕ n (c n) = 1 ∧
46:         ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n → ε n * ϕ n y ≤ 2 :=
47:   StableExtraction.exists_normalized_scales_on_closedSource isClosed_complexStrip
48:     hϕ hϕ₀ hz hz₀ hlim hblow
49: 
50: private theorem not_both_distances_finite {c : ℕ → ℂ} {ε : ℕ → ℝ} {b t : ℝ}
51:     (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
```

```lean
64: theorem exists_strip_rescaling_trichotomy {c : ℕ → ℂ} {ε : ℕ → ℝ}
65:     (hc : ∀ n, c n ∈ complexStrip) (hε : ∀ n, 0 < ε n)
66:     (hε₀ : Tendsto ε atTop (𝓝 0)) :
67:     ∃ σ : ℕ → ℕ, StrictMono σ ∧
68:       ((Tendsto (fun n ↦ (c (σ n)).im / ε (σ n)) atTop atTop ∧
69:         Tendsto (fun n ↦ (1 - (c (σ n)).im) / ε (σ n)) atTop atTop) ∨
70:       (∃ b ≥ 0, Tendsto (fun n ↦ (c (σ n)).im / ε (σ n)) atTop (𝓝 b) ∧
71:         Tendsto (fun n ↦ (1 - (c (σ n)).im) / ε (σ n)) atTop atTop) ∨
72:       (∃ t ≥ 0, Tendsto (fun n ↦ (1 - (c (σ n)).im) / ε (σ n)) atTop (𝓝 t) ∧
73:         Tendsto (fun n ↦ (c (σ n)).im / ε (σ n)) atTop atTop)) := by
74:   obtain ⟨σ, hσ, hb⟩ := StableExtraction.exists_subseq_finite_or_infinite
```

## JainFirst/Floer/NativeStripC0GradientCompact.lean

SHA256 8f4a4c8e8bde1befea921994152e152efc6f956332991238945c5b64f13a38da

```lean
30: theorem nativeC0_compact_uniform_bound_of_no_diverging_diagonal
31:     {X : Type*} [MetricSpace X]
32:     (f : ℕ → X → ℝ) (K : Set X) (hK : IsCompact K)
33:     (hf : ∀ n, ContinuousOn (f n) K)
34:     (hNo : ∀ (φ : ℕ → ℕ) (z : ℕ → X) (z₀ : X),
35:       Tendsto φ atTop atTop → (∀ n, z n ∈ K) →
36:       Tendsto z atTop (𝓝 z₀) →
37:       ¬ Tendsto (fun n ↦ f (φ n) (z n)) atTop atTop) :
38:     ∃ C : ℝ, ∀ n z, z ∈ K → f n z ≤ C := by
39:   classical
40:   by_contra! hbad
41:   have hprefix (N : ℕ) : ∃ B : ℝ, ∀ n < N, ∀ z ∈ K, f n z ≤ B := by
42:     choose b hb using fun n : Fin N ↦ hK.bddAbove_image (hf n)
43:     obtain ⟨B, hB⟩ := (Set.finite_range b).bddAbove
```
