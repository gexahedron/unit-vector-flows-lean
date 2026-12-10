# Independent V12 selected-packet repair review

## Verdict and exact candidate

The candidate is a faithful source-only repair of the two failing proof regions in `SelectedIdentityAdoption.lean`. I found no added mathematical premise, replacement of the original selected member, or change to the public contract. It is ready for integration and an actual compiler rerun; this review does not claim compilation or action acceptance.

| Item | Exact binding |
|---|---|
| Base proof commit | `2c4efc30e1ae9765bc23910c353b79ac030068a8` |
| Source path | `JainFirst/Unconditional/RelativeIdentityRegularity/SelectedIdentityAdoption.lean` |
| Original SHA256 | `a867f2f20621faa6abdfb668e73e5b34dc4c9982eefd2d1a652336c3cc63b91d` |
| Original Git blob | `b8fb340c75abe1f1daaff7f6987ac8ed9e61b883` |
| Candidate SHA256 | `6e532e98740120ff98ccba9e48e2f064a3738f3ec6f07530b0de873e46edfec7` |
| Candidate Git blob | `bca1a2b236784d015fdb077b075723bd3537c459` |
| Candidate bytes | 24,227 |
| Patch SHA256 | `3694d53ef3a8480682042defaf3dbed428a897fcbbf9f4ed588fa8bc84b605fb` |
| Author manifest SHA256 | `fd7cc543d9abaa17fe452a312dcaf454b72b6388401f5c70886239220613df6c` |
| Authenticated V12 failure-log SHA256 | `5f8cb7b245503a7130baa160de76de9579039218902877f633a501b4806c1ac8` |

I checked every author-manifest member's length, SHA256 and Git-blob identity; compared the preserved original with the exact published Git object; and compared the complete preserved compiler log with the independently authenticated V12 archive. I independently reconstructed the candidate using exactly the density replacement, the local profile-transport insertion, and its two applications. No additional byte changes remain.

## Whole-density transport

The failed finite-energy proof used a pointwise density identity beneath a whole-function integrability predicate. The candidate explicitly builds

`continuationDensity (ContinuationData.ofStripData Datum) u₀.map = stripDensity Datum u₀.map`

with `funext (identity_density Datum u₀.map)`. It first obtains the original continuation-energy hypothesis after the existing `translatedData_zero` rewrite, then rewrites its entire integrand by that function equality.

The map is the same `u₀.map`, the strip datum remains `Datum`, the domain is the same `Floer.openStrip`, and the `IntegrableOn` volume instance is unchanged. No new finiteness assumption or bound is introduced. The explicit intermediate proposition matches the continuation-density proposition printed in the actual V12 diagnostic.

The construction's map, chord endpoints, boundary fields, smoothness and equation proof are otherwise untouched. The candidate does not replace a native solution with a different strip.

## Original profile packet

The local `hTransport` implication takes two equal smooth functions, `hfg : f = g`, and transports the complete existential packet from the original profile `g` to the required profile `f`. After `subst g`, both profiles are literally the same function. The remaining smoothness witnesses are proofs of the same proposition, so proof irrelevance makes the packet types definitionally equal. The proof is the identity function `fun h ↦ h`.

This avoids simplifying inside opaque embedding wrappers. It does not reconstruct the member selector or choose a new certificate.

Both applications have the correct orientation: the previously proved `hp` identifies the zero-neck profile with the appropriate original cylindrical profile. The incoming application consumes the exact existing witness

`⟨S.inRadius s hs, S.inLimit s hs, S.inSelect s hs b, hStage.2 hs⟩`,

and the outgoing application consumes

`⟨S.outRadius s, S.outLimit s, S.outSelect s b, hStage.1⟩`.

Those witness expressions are byte-unchanged. The same S, stage s, member parameter b, weight δ, original radius/limit, and full-strip/full-chord selection quantifiers are retained. Incoming still uses the original condition `edge ∉ s`; no placeholder incoming case or empty-stage exclusion is added.

## Unchanged interfaces and downstream obligations

The complete `zeroChosen` theorem, including its statement and proof, is byte-identical. So are the later retained-stage selector and actual same-P derivative capstone. Imports, options, preceding section parameters, public signatures, and all declared head names/kinds remain unchanged.

The candidate adds no public declaration, axiom, theorem hypothesis, selection operation, chart, weight, resource limit, or global instance. Its new helper is local to the original proof. The intended inventory remains 15 implementation origins, 81 public heads and 11 expanded definitions, with 16 fresh roots including Audit.

V12 also reported a kernel frame-index mismatch involving `v.map` and `u₀.map` after the ordinary-strip declaration had failed to register. Leaving `zeroChosen` untouched is appropriately bounded: the next compiler run must check whether repairing the preceding declaration resolves that consequence. This source review does not assert that it already has.

The actual V12 evidence still consists of 13 incremental passes, one failed root and one blocked root. The fresh build, Audit, runtime verifier and final contract acceptance remain outstanding; the original action remains Open.
