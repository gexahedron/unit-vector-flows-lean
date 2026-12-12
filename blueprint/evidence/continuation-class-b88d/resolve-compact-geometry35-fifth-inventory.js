// Pure in-memory metadata resolver. No I/O and no expanded inventory publication.
// Reconstruct the prior bounded layers through the fourth; pass the exact fourth-layer text here.
function resolveGeometry35FifthInventory(previousText, deltaText, sha256) {
  const require = (ok, message) => { if (!ok) throw new Error(message); };
  const previous = JSON.parse(previousText), delta = JSON.parse(deltaText);
  require(delta.schema === "compact-geometry35-fifth-bounded-source-delta-v1", "Wrong delta schema");
  require(sha256(previousText) === delta.prior_inventory.effective_sha256, "Wrong prior inventory bytes");
  require(delta.prior_inventory.effective_sha256 === "9eb9db942621815b92b5f99d7cf26d8793f0a6805146ca4543fce617926f7e94", "Wrong prior digest");
  require(previous.modules.length === 35 && delta.updates.length === 2, "Wrong source scope");
  require(new Set(delta.updates.map(x => x.module)).size === 2, "Duplicate source update");
  require(delta.full_expanded_inventory_published === false, "Unexpected publication claim");
  const result = JSON.parse(previousText);
  for (const update of delta.updates) {
    const m = result.modules.find(x => x.module === update.module);
    require(m && m.path === update.path && m.sha === update.old_blob &&
      m.source_sha256 === update.old_source_sha256, "Old source binding differs: " + update.module);
    require(/^[0-9a-f]{40}$/.test(update.new_blob) && /^[0-9a-f]{64}$/.test(update.source_sha256), "Malformed new source identity");
    require(Number.isSafeInteger(update.utf8_bytes) && update.utf8_bytes > 0 &&
      Number.isSafeInteger(update.lines) && update.lines > 0, "Malformed source metrics");
    require(update.public_headers_unchanged && update.material_declarations_unchanged &&
      update.imports_options_guards_private_declaration_names_unchanged, "Changed source scope");
    m.sha = update.new_blob;
    m.source_sha256 = update.source_sha256;
    m.utf8_bytes = update.utf8_bytes;
    m.lines = update.lines;
  }
  for (const h of delta.unchanged_complete_header_checks) {
    const old = result.required_public_heads.find(x => x.name === h.name && x.owner === h.owner);
    require(old && h.complete_header_unchanged && old.source_statement_sha256 === h.sha256 &&
      sha256(old.source_statement) === h.sha256, "Header metadata differs: " + h.name);
  }
  require(delta.unchanged_complete_header_checks.length === 2, "Wrong affected header count");
  for (const d of delta.unchanged_material_declaration_checks) {
    const old = result.material_contract_definitions.find(x => x.name === d.name && x.owner === d.owner);
    require(old && d.complete_material_declaration_unchanged && old.source_declaration_sha256 === d.sha256 &&
      sha256(old.source_declaration) === d.sha256, "Material metadata differs: " + d.name);
  }
  require(delta.unchanged_material_declaration_checks.length === 0, "Wrong affected material count");
  for (const key of Object.keys(previous.counts))
    if (key !== "source_utf8_bytes") require(previous.counts[key] === delta.final_counts[key], "Changed count: " + key);
  const total = result.modules.reduce((n, m) => n + m.utf8_bytes, 0);
  require(total === delta.final_counts.source_utf8_bytes, "Wrong total source bytes");
  result.counts.source_utf8_bytes = total;
  for (const key of ["status", "base_commit", "base_tree", "retry_binding"]) result[key] = delta.metadata[key];
  for (const key of ["required_public_heads", "material_contract_definitions", "explicit_private_declarations",
                     "existing_boundary_imports", "topological_order", "pin_binding", "acceptance_gates"])
    require(JSON.stringify(result[key]) === JSON.stringify(previous[key]), "Changed protected metadata: " + key);
  const text = JSON.stringify(result, null, 2) + "\n", digest = sha256(text);
  require(digest === delta.expected_effective_inventory_sha256, "Effective inventory digest mismatch");
  return { inventory: result, text, sha256: digest, full_inventory_published: false };
}
