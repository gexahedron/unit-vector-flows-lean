# Continuity v2 — unaccepted failure history

Run 47675538090 / job 146164348269 failed in NativeTrineRegionalContinuityTube.
Proof: baf93d7f37457573f2edf2d3b93698d021b41c9d. Published helper:
403a24d43413a7a1c179d9942be8a33ac639e8fa. No compiler/artifact acceptance
exists for this epoch. The exact provider record and complete job log are
retained as provider.json and job.log. Their SHA-256 values are respectively
b10549d71e793ad6531a7b22d549070313cf2c0654255bd60fa4d2e8c5ddbd88 and
e46d911d079f3d1289874987d973042dee5f24e73b25f916eb515bdccfc9e80e.

Provider artifact 15998918033 has recorded ZIP digest
a717bdb447c6bd0e485a00d31c7740ac9978cafbb36680ff408cd8cce4687ff1.
That artifact is explicitly unaccepted. Its ZIP and compiled outputs are not
included or reconstructed here. This packet preserves only the observed
failure metadata/log and historical script/review bytes. Its saved progress
cache is not used by v5. The v5 workflow uses the accepted first-v2 checkpoint,
with all seven owned roots freshly compiled strictly.

The hosted/ and tools/ files are historical, including an unused integrator
and packager whose acceptance gates were never satisfied for v2. They must
not be described as current verification or proof acceptance.
