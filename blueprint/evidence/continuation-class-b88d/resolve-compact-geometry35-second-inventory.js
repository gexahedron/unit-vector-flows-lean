// Pure in-memory resolver. Does not read or write files or contact a network.
// The complete expanded inventory is not published. Keep it in memory for the existing validators.
function resolveGeometry35RetryInventory(baseText, deltaText, sha256) {
  const require = (ok, message) => { if (!ok) throw new Error(message); };
  const base = JSON.parse(baseText), delta = JSON.parse(deltaText);
  require(delta.schema === "compact-geometry35-bounded-retry-delta-v1", "Wrong delta schema");
  require(sha256(baseText) === delta.baseline_inventory.sha256, "Wrong immutable base bytes");
  require(delta.baseline_inventory.blob === "4ff9aa0454610fa2f67f01933837f484de8bae22", "Wrong base object");
  require(base.modules.length === 35 && delta.updates.length === 10, "Wrong source scope");
  require(new Set(delta.updates.map(x => x.module)).size === 10, "Duplicate source update");
  const result = JSON.parse(JSON.stringify(base));
  const owners = new Set(result.modules.map(m => m.module));
  for (const update of delta.updates) {
    const m = result.modules.find(m => m.module === update.module);
    require(m && m.sha === update.old_blob, "Old source mismatch: " + update.module);
    require(/^[0-9a-f]{40}$/.test(update.new_blob) && /^[0-9a-f]{64}$/.test(update.source_sha256), "Malformed source binding");
    m.sha = update.new_blob;
    m.source_sha256 = update.source_sha256;
    m.utf8_bytes = update.utf8_bytes;
    m.lines = update.lines;
    for (const insertion of update.import_insertions) {
      require(insertion.kind === "ordinary import", "Unexpected import kind");
      const at = m.imports.indexOf(insertion.after);
      require(at >= 0 && !m.imports.includes(insertion.module), "Invalid import insertion");
      m.imports.splice(at + 1, 0, insertion.module);
    }
    m.ownerDependencies = m.imports.filter(n => owners.has(n));
    m.boundaryDependencies = m.imports.filter(n => !owners.has(n));
  }
  const boundaryNames = new Set(result.modules.flatMap(m => m.boundaryDependencies));
  const boundary = new Map(result.existing_boundary_imports.map(b => [b.module, b]));
  require(delta.new_boundary_imports.length === 2, "Wrong new boundary scope");
  for (const b of delta.new_boundary_imports) {
    require(!boundary.has(b.module), "Duplicate new boundary");
    boundary.set(b.module, JSON.parse(JSON.stringify(b)));
  }
  result.existing_boundary_imports = [...boundaryNames].sort().map(module => {
    const b = boundary.get(module);
    require(b, "Unbound import: " + module);
    if (module.startsWith("JainFirst.")) {
      b.source_ref = delta.metadata.base_commit;
      b.bound = true;
    }
    return b;
  });
  require(result.existing_boundary_imports.length === 61, "Wrong final boundary count");
  result.status = delta.metadata.status;
  result.base_commit = delta.metadata.base_commit;
  result.base_tree = delta.metadata.base_tree;
  for (const k of Object.keys(base.counts)) {
    if (!["source_utf8_bytes", "direct_boundary_imports"].includes(k))
      require(base.counts[k] === delta.final_counts[k], "Changed audit obligation: " + k);
  }
  require(result.modules.reduce((n, m) => n + m.utf8_bytes, 0) === delta.final_counts.source_utf8_bytes, "Wrong source byte total");
  result.counts.source_utf8_bytes = delta.final_counts.source_utf8_bytes;
  result.counts.direct_boundary_imports = delta.final_counts.direct_boundary_imports;
  result.prepared_root_stage.status = delta.metadata.prepared_root_stage_status;
  result.prepared_root_stage.acceptance = delta.metadata.prepared_root_stage_acceptance;
  result.retry_binding = delta.metadata.retry_binding;
  for (const k of ["required_public_heads", "material_contract_definitions", "explicit_private_declarations", "topological_order"])
    require(JSON.stringify(result[k]) === JSON.stringify(base[k]), "Changed preserved scope: " + k);
  const text = JSON.stringify(result, null, 2) + "\n";
  const digest = sha256(text);
  require(digest === delta.expected_effective_inventory_sha256, "Effective inventory digest mismatch");
  return { inventory: result, text, sha256: digest, full_inventory_published: false };
}
