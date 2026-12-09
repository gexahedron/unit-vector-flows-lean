# Independent review of bounded startup-state loading

Reviewer: `ownership_and_target`; author: `cache_and_build`.

**Result: PASS for source review and the bounded startup-state checks below.**
This supports the cache owner's next preparation-only startup measurement. It
is not a Lean compilation, a complete real-memo startup measurement, a fresh
root/audit gate, or original-contract acceptance.

## Reviewed change and unchanged proof checks

The candidate streams the authenticated qualification into one source digest
and six ordered output digests per module. Before returning that table it
checks the complete pinned file SHA-256, compiler identity, schema, empty
missing-external list, uniqueness and the exact 11,320-module count. Each row
must contain exactly the six expected artifact suffixes and valid digests.
The canonical reader bounds each input line to 64 KiB and each decoded member
to 2 MiB. It does not retain the entire 44 MB JSON document.

The legacy stat memo is streamed into a temporary SQLite index. Its input
files are hashed before ingestion and checked against the complete streamed
bytes and memo schema before the completed index is activated. Duplicate
paths within a seed file are rejected; later ordered fragments retain their
previous override semantics. The five-field device/inode/size/mtime/ctime
stamp comparison is unchanged. SQLite has a 2 MiB page-cache setting, no
memory mapping and file-backed temporary storage; the Python LRU is bounded
to 4,096 entries and is cleared before admission.

The driver diff preserves the current-source and imported/output artifact
comparisons, strict compiler command and receipt checks, input stability
check, private invocation lock and per-compiler shared-slot admission. The
child still inherits both lock descriptors. Hashing and dependency probes
remain outside the proof compiler's shared slot. The optimized-Python refusal
is unchanged. The new memo and compact table supply acceleration; they do not
replace any compiler or mathematical acceptance gate.

## Concrete findings corrected before testing

The initial parser did not require the final root brace or reject trailing
bytes outside its target object. The author added canonical root framing,
member/root comma checks and strict parsing of the memo's files/schema/optional
string scope fields. A final singleton-key check rejects a second inline
root field on a scalar line. These corrections were reviewed in final helper
`578b69700d04d250b35e8748d0fc9eb5b2b2386846eb187f6532cfd20c94eac8`.

## Executed bounded checks

The saved suite completed once with exit code zero. Its 25 checks cover:

- Canonical nested and escaped members against the standard JSON parser;
  empty target objects in both first and last field positions; duplicate,
  missing and truncated target sections/entries; root truncation and trailing
  junk; and explicit line/member size bounds.
- Memo schema, stamp and digest rejection; duplicate seed paths; exact
  five-field cache misses; fragment precedence; completed-index reuse;
  invalidation after changed seed contents; and a complete empty memo.
- SQLite cache settings and bounded driver LRU eviction, index lookups and
  changed-file behavior.
- Exact six-artifact, whole-file SHA and module-count rejection, followed by
  one streaming pass over the actual authenticated qualification file.

That actual file was **44,341,927 bytes**, SHA-256
`570f2cb42118ba3078ab1c72b850625baefdbc2b84ea31b22d548b6abcc28bf6`.
The reader returned **11,320 unique modules and 67,920 output digests**.
The check process had a **256 MiB address-space limit** and recorded a peak
RSS of **26,752 KiB**. This is the bounded check process's measurement, not
the full real-memo driver startup's peak memory.

One additional small regression fixture exercised the final singleton scalar
guard directly. A syntactically valid JSON line containing schema plus an
unexpected inline root field was rejected, and neither an active index nor a
pending temporary index remained. It did not repeat the qualification scan.

The suite only created tiny isolated SQLite fixtures. It did not import the
actual 33 MB memo into an index, invoke driver main or Lean, modify the actual
memo database, or rehash compiler/runtime artifacts. The real preparation-only
startup remains a separate cache-owner measurement.

## Recovery and source bindings

The earlier attempted launch obtained no execution session or test result
while the environment was offline. After recovery, the saved original suite
survived with SHA-256
`926e225a8a5e0df402f269457ea35f838b4cc9e25f7ec231668018cddf32d664`.
No source-only reconstruction was needed. A separate tested copy changed only
the temporary fixture directory to restored tmpfs; every check remained
unchanged. That copy has SHA-256
`5eebaf9053b4084f54986a884dcf1dacc330c8cd28c162a3ffe08888b256727d`.

The driver candidate is
`554047b067c9086111e50ffa487356b2e77014458032253508d1a7e60dba177b`;
the reviewed preserved baseline is
`2bec2f049238eb45ba40b53534f4e4a7ca7b5a0831108e55b00ba21b1d39e706`.
The companion JSON binds these source bytes, both check reports and this
review. No action status is promoted by this infrastructure review.
