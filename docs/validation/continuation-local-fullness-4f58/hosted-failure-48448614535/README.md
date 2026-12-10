# Failed hosted audit checkpoint

Run 48448614535, attempt 1, checked immutable proof commit `8aae6fe5829cafb925b5882268572ce5dbfa2054` under controller `1634eec59bd51fc73bf5df59b57d87b176edb4a1`. Native source/cache qualification, the direct IVT prerequisite, and all seven implementation modules passed. The exhaustive Audit alone failed with `lean::memory_exception` at its 6000 MiB interpreter budget. No actual-expression or axiom audit rows were emitted, and no audit acceptance is claimed.

This directory preserves the original raw compiler records, exact failing log, driver and hosted job logs, provenance, provider metadata, and the original packet manifest. The full original artifact is identified with its immutable run, attempt, artifact ID, SHA256 and byte count in `checkpoint.json`; the complete binary packet is not duplicated here. The checkpoint remains diagnostic evidence only. The blueprint action remains Open.

The next scoped run changes only the controller memory cap to 12000 MiB. It keeps the same proof source, full expression rendering, omission rejection, actual owner/export checks and recursive axiom checks. Independent source-only reviews cover that exact four-literal controller diff. Successful compilation plus complete independent audit and original-contract review are still required.
