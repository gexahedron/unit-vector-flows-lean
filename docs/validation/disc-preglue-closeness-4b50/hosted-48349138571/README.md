# Failed cache-producing predecessor

Run 48349138571, attempt 1, checked PR head b8ef2d2d902f8dacb9198bc49d436e38af256813
in integration 02ebbb3928d8b2245091062431a6589fb836411a. This source predates
the repaired head 75848a3834d2d4a05e0692eb02020749a021d1cc.

The run failed incrementally on the same OriginalConvergence and PaperGeometry
elaboration diagnostics as the first hosted attempt. It did not enter the strict
fresh phase and is not acceptance evidence. It successfully restored the first
scoped dependency cache and saved incremental progress for the repaired run.

The original provider ZIP, complete job log, service metadata, manifest and
byte-integrity report are preserved here. The original source and failed build
summary are inside artifact.zip. The ZIP is 116209 bytes, SHA256
a7a0d6dbba0601dc6306e6c099decd5a4dac7492141a4ee2c580431f989f1446.
