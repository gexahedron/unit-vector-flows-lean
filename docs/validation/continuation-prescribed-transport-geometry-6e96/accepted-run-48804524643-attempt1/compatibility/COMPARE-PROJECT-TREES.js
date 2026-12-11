function compareProjectTrees(proof, current, owned) {
  if (proof.truncated !== false || current.truncated !== false) throw new Error("Incomplete Git tree");
  function blobs(tree) {
    const seen = new Set(), result = new Map();
    for (const entry of tree.tree) {
      if (seen.has(entry.path)) throw new Error("Duplicate Git path");
      seen.add(entry.path);
      if (entry.type === "blob") {
        if (entry.mode !== "100644") throw new Error("Unexpected project blob mode");
        result.set("JainFirst/" + entry.path, entry);
      } else if (entry.type !== "tree") throw new Error("Unexpected project entry type");
    }
    return result;
  }
  const a = blobs(proof), b = blobs(current);
  const changed = [], missing = [], added = [];
  for (const [path, entry] of a) {
    const other = b.get(path);
    if (!other) missing.push({path, source_blob: entry.sha});
    else if (other.sha !== entry.sha || other.mode !== entry.mode || other.type !== entry.type)
      changed.push({path, source_blob: entry.sha, current_blob: other.sha});
  }
  for (const [path, entry] of b) if (!a.has(path)) added.push({path, current_blob: entry.sha});
  const sort = rows => rows.sort((x, y) => x.path < y.path ? -1 : x.path > y.path ? 1 : 0);
  sort(missing); sort(changed); sort(added);
  const expected = Object.keys(owned).sort();
  if (JSON.stringify(missing.map(x => x.path)) !== JSON.stringify(expected)) throw new Error("Unexpected missing inherited source");
  for (const row of missing) if (owned[row.path] !== row.source_blob) throw new Error("Owned source pin changed");
  if (changed.length) throw new Error("Changed common project source");
  return {
    proof_tree: proof.sha, current_tree: current.sha,
    proof_entries: proof.tree.length, current_entries: current.tree.length,
    proof_blobs: a.size, current_blobs: b.size,
    proof_lean_files: [...a.keys()].filter(p => p.endsWith(".lean")).length,
    current_lean_files: [...b.keys()].filter(p => p.endsWith(".lean")).length,
    common_identical_blobs: a.size - missing.length,
    changed_common: changed, proof_only_owned: missing,
    current_only_count: added.length,
    canonical_common: [...a].filter(([p]) => b.has(p)).sort(([x], [y]) => x < y ? -1 : x > y ? 1 : 0).map(([p, e]) => p + "\\0" + e.mode + "\\0" + e.sha + "\\n").join(""),
    canonical_current_only: added.map(e => e.path + "\\0" + e.current_blob + "\\n").join("")
  };
}
