# Public instance visibility after the authenticated 0ef failure

The failed source is 0ef1a49f1dea74d2c352736c9ea0cff7a90f1a2b; its consumer
SHA256 is d09be32edf3fd382e61c58fbd6b7b0e7a02b2dad415037602320e1ff30838705.
Run 48534724998 produced artifact 16404523367. The authenticated module log is
6,153,687 bytes, SHA256 cf9e5a917d27d572edf290c10129b87563742e6c460eb2efe1d87d8645e446ab.
NormedSpace synthesis failed in public packet fields at lines 159/161 and the
exposed sectionMap at line 183. The existing private canonical helper definitions
themselves elaborated. The subsequent section identifications also failed.

## Pinned compiler mechanism

Lean v4.36.0 resolves to immutable commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
The exact immutable source fetches matched the initial tag fetches. Full source
hashes and primary URLs are in primary-source-record.json.

SynthInstance.lean:222–228 discards constant-valued instance candidates when
`env.isExporting && !env.contains constName`. The source comment explicitly
describes filtering private instances from public scope. Locally registering an
instance declaration does not turn that declaration into a local context variable.
MutualDef.lean:1218–1225 elaborates public headers with exporting enabled;
1386–1394 separately controls exporting for values and theorem proofs.

The accepted MovingAttachment supplier uses explicit @ContDiffOn canonical
structures in its public smoothness conclusion and private jet helpers inside
the construction proof. Our public packet fields and exposed sectionMap require
the same jet structures in public elaboration. Successful private helper bodies
therefore did not establish their availability at these use sites.

## Exact repair and remaining gate

Exactly three `private local instance` modifiers become `public local instance`:
retainedConsumerReferenceJetNormedSpace, retainedConsumerReferenceJetFibreNormedSpace,
and retainedConsumerCoefficientDomainNormedSpace. All instance parameters, types
and bodies remain byte-identical, with the same canonical finite-feature,
continuous-linear-map and product structures. Local registration scope remains
local; the three declarations become publicly available in the already exposed
section. No norm, caller premise, coefficient tuple, reference or section is changed.

The full inverse of these three replacements recovers the failed source exactly.
Imports and the entire atlas/public packet/theorem tail are byte-identical. The
candidate has 14,771 bytes, SHA256 a8f03de32580b198474d867383771a7f10a98778bcb499a1a0ec891d6143851c,
Git blob d01e82743b2e24735293151db74421ab73d8a059. Root published that exact trial
as d2755c0c92e57565419fd87610e7736228d4597c after independent source review.

The exhaustive owned-origin audit will now encounter the three canonical helpers
as public declarations. Its seven origins, 24 required heads, constructor type and
literal section body remain unchanged. Fresh full types, inventory and recursive
axioms are still mandatory. No successful consumer/Audit run is claimed here.

The termR²/termRD messages are pretty-printer recovery notes. Complex.instNorm and
nhds notes may be downstream of the recovered failed sectionMap term; no extra
exposure import was added. Fresh diagnostics must decide whether a separate
conversion problem remains. No local Lean process or active checkout edit ran.
