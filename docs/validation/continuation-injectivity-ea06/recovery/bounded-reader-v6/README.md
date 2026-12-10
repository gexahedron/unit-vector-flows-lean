# Bounded review of the complete actual Audit output

The standalone verifier is frozen at SHA256 `4ecd4b4ae669c9070bc3690b25f05e924b2232dd9b066f1451c84bb047505e11`. Independent and root source reviews preserve all 126 original main checks, seven original source-reader functions, producer/scope pins and all actual Audit predicates. The finite raw-row bound is 512 MiB; every full raw JSON row and decoded type/body string is retained losslessly. Required public types are compared byte-for-byte as streams.

The 27 focused tests concern transport and JSON semantics only. They do not grant proof acceptance. The observational wrapper records one actual invocation separately and does not alter the verifier.

`prepare_compressed_publication_v5.py` is the exact recovered historical preparer, SHA256 `625734ac7777845a2957a6abcfe333a196125fc3dbc3cb9a955e6b83b37dd6be`. It is preserved for review of the forthcoming v6 pin/filename and bounded-part-size update; it is not activated for the v6 report.

The source-restoration receipt is a base64 encoding of gzip-compressed original JSON. Decode base64, then gunzip, to obtain the complete 3,110-path receipt with SHA256 `cf2c040a85834984e386f62fdb21982b09496133f9e89e1b468e89cdec2b652e`. This is source-byte evidence only. The original final hosted artifact was reacquired once after the local reset and still has its authenticated digest.

Actual packet, emitted semantic and final integration acceptance remain separately required. The blueprint target is Open in this source checkpoint.
