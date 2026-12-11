'use strict';

// Pure bounded inventory resolver. No I/O, source fetching, activation, or ref mutation.
// Both inventory texts use exactly JSON.stringify, without a terminal LF.
function resolveCompactTopologySecondInventory(inputText, deltaText, sha256) {
  return compactTopologySecondTransform(inputText, deltaText, sha256, false);
}
function invertCompactTopologySecondInventory(outputText, deltaText, sha256) {
  return compactTopologySecondTransform(outputText, deltaText, sha256, true);
}
function compactTopologySecondTransform(text, deltaText, sha256, inverse) {
  const fail = m => { throw new Error('compact-topology-second: ' + m); };
  const need = (b,m) => { if (!b) fail(m); };
  const j = JSON.stringify;
  const eq = (a,b,m) => need(j(a) === j(b),m);
  const bytes = s => unescape(encodeURIComponent(s)).length;
  const copy = x => JSON.parse(j(x));
  const count = (s,x) => s.split(x).length - 1;
  const atLine = (s,x) => {
    need(count(s,x) === 1,'declaration must occur once');
    return s.slice(0,s.indexOf(x)).split('\n').length;
  };
  const replace = (s,edits,required) => {
    for (const e of edits) {
      need(typeof e.before === 'string' && e.before.length > 0 && typeof e.after === 'string' && e.after.length > 0,'edit strings');
      const n=count(s,e.before);
      need(required ? n === 1 : n === 0 || n === 1,'nonunique/missing edit');
      if (n) s=s.replace(e.before,e.after);
    }
    return s;
  };
  const imports = s => s.split('\n').filter(l => /^(?:public )?import(?: all)? /.test(l));
  const controls = s => s.split('\n').filter(l => /^(?:set_option|#guard_msgs|#print axioms)/.test(l));
  const d=JSON.parse(deltaText);
  const value=JSON.parse(text);
  need(j(value) === text,'noncanonical inventory text');
  need(d.schema === 'continuation-class-compact-topology-second-inventory-delta/v1','delta schema');
  need(d.input.sha256 === '21b50ebdeb3f763c6679b2ca265c5be2f815f51511a26f4b97f1e488e0f7bbe8' && d.input.utf8_bytes === 360356,'fixed input binding');
  const from=inverse ? d.output : d.input;
  const to=inverse ? d.input : d.output;
  need(sha256(text) === from.sha256 && bytes(text) === from.utf8_bytes,'inventory integrity');
  eq(value.scope,d.scope,'scope changed');
  need(value.owners.length === 15 && value.required_public.length === 45 && value.material_body_obligations.length === 7 && value.private_named_type_obligations.length === 14,'scope counts');
  need(value.scope.planned_owned_fresh_sources_with_audit === 16,'fresh scope');
  const allowed = {
    CompactOriginalReadyParentConvergence:['0807a7f01c9273a0bfd5537ead589e3b8ba985ea','fb12d07438766d6bf56741768628f7123e3038e2'],
    CompactOriginalFrozenClassReadback:['21be373c329a8253cbf3e19d495c225f2ed0fda9','04dd250c6ff4b82cb693c7070d68a9f831c6c828'],
    CompactOriginalMatchedLevelExistence:['b2ce4f968e6af02aa949acdd5cc18a2d353571ba','ef01c90a601942119df64ef2a2ed84a718234e14'],
    CompactOriginalAllRootExteriorJunction:['d0f31d7a3b5c8ae9b441c5253e7b3c6fa3d39098','76e19f44e94e5d8fc8a430ecbfb39af76d9e6484'],
    CompactOriginalConservationTarget:['bdfd7f6b668459156341ff60660d8b422c836abf','503b84a0bb2094733e3467a41a0e7507ed93644f'],
    CompactOriginalFiniteForestExcision:['43c04fe8123b1d52782b41f21e030447b29c6ca7','da2983ff780ec965e86942fcdf33f4bce7410b87']
  };
  need(d.source_replacements.length === 6,'six source owners');
  need(new Set(d.source_replacements.map(c=>c.module)).size === 6,'unique source owners');
  const out=copy(value);
  for (const [key,h] of Object.entries(d.protected_sections)) {
    need(key in value && sha256(j(value[key])) === h,'protected section ' + key);
  }
  need(Object.keys(d.protected_sections).length === 19,'nineteen protected historical sections');
  const historyKey='second_topology_compile_repairs';
  if (inverse) {
    eq(out[historyKey],d.history,'history binding');
    delete out[historyKey];
  } else need(!(historyKey in out),'history already exists');
  let publicCount=0,privateCount=0,publicProofChanges=0,publicPositionChanges=0;
  for (const c of d.source_replacements) {
    const short=c.module.split('.').pop();
    need(c.module === 'JainFirst.Unconditional.ContinuationLevelClass.'+short && short in allowed,'allowed owner');
    eq([c.before_blob,c.after_blob],allowed[short],'source pair');
    const found=out.owners.filter(o=>o.module===c.module);
    need(found.length === 1,'unique owner');
    const o=found[0];
    need(o.path===c.path,'path');
    const before=inverse?'after':'before',after=inverse?'before':'after';
    need(o.blob_sha===c[before+'_blob'],'owner source blob');
    need(o.source_character_count===c[before+'_utf16'],'owner character metric');
    const old=o.full_source;
    need(sha256(old)===c[before+'_sha256'] && bytes(old)===c[before+'_utf8_bytes'] && old.length===c[before+'_utf16'],'source integrity');
    const edits=inverse ? c.replacements.slice().reverse().map(e=>({before:e.after,after:e.before})) : c.replacements;
    const source=replace(old,edits,true);
    need(sha256(source)===c[after+'_sha256'] && bytes(source)===c[after+'_utf8_bytes'] && source.length===c[after+'_utf16'],'replacement source integrity');
    eq(o.imports,c['imports_'+before],'stored imports');
    eq(imports(old),c['imports_'+before],'source imports before');
    eq(imports(source),c['imports_'+after],'source imports after');
    eq(controls(old),controls(source),'controls changed');
    need(sha256(j(controls(old)))===c.controls_sha256,'controls binding');
    for (const [visibility,key] of [['public','public_declarations'],['private','private_declarations']]) {
      const expected=c.declarations.filter(r=>r.visibility===visibility);
      need(expected.length===o[key].length,'complete declaration coverage');
      for (const decl of o[key]) {
        const rows=expected.filter(r=>r.name===decl.name);need(rows.length===1,'unique declaration binding');
        const r=rows[0];
        need(decl.line===r[before+'_line'] && atLine(old,decl.full_source_declaration)===decl.line,'old declaration position');
        need(sha256(decl.source_header)===r[before+'_header_sha256'] && sha256(decl.full_source_declaration)===r[before+'_declaration_sha256'],'old declaration contents');
        const full=replace(decl.full_source_declaration,edits,false);
        const header=replace(decl.source_header,edits,false);
        const position=atLine(source,full);
        need(sha256(header)===r[after+'_header_sha256'] && sha256(full)===r[after+'_declaration_sha256'],'new declaration contents');
        need(position===r[after+'_line'],'new declaration position');
        if (visibility==='public') {
          need(header===decl.source_header,'public header changed');
          publicCount++;publicProofChanges+=Number(full!==decl.full_source_declaration);
          publicPositionChanges+=Number(position!==decl.line);
        } else {
          need(short==='CompactOriginalFrozenClassReadback','private change owner');
          eq(decl.source_header,r[before+'_header'],'private old header');eq(header,r[after+'_header'],'private new header');
          need(decl.full_source_declaration.slice(decl.source_header.length)===full.slice(header.length),'private proof changed');
          privateCount++;
        }
        if ('material_definition_body' in decl) {
          need(full===decl.full_source_declaration && header===decl.source_header,'material declaration changed');
          need(full.includes(decl.material_definition_body),'material body source match');
        }
        decl.full_source_declaration=full;decl.source_header=header;decl.line=position;
      }
    }
    o.full_source=source;o.blob_sha=c[after+'_blob'];o.source_character_count=source.length;o.imports=c['imports_'+after];
  }
  need(publicCount===9 && privateCount===2 && publicProofChanges===4 && publicPositionChanges===2,'declaration delta counts');
  need(d.material_source_rebindings.length===1,'one material rebind');
  for (const r of d.material_source_rebindings) {
    const rows=out.material_body_obligations.filter(m=>m.owner===r.owner && m.user_name===r.user_name);
    need(rows.length===1,'unique material');const m=rows[0];
    need(m.owner_blob_sha===(inverse?r.after_blob:r.before_blob),'material old source');
    need(sha256(m.source_header)===r.header_sha256 && sha256(m.material_definition_body)===r.body_sha256 && sha256(m.full_source_declaration)===r.full_declaration_sha256,'material texts changed');
    m.owner_blob_sha=inverse?r.before_blob:r.after_blob;
  }
  need(d.direct_boundary_additions.length===2,'two direct API additions');
  for (const b of d.direct_boundary_additions) {
    const matches=out.direct_repository_boundaries.filter(x=>x.module===b.module);
    if (inverse) {
      need(matches.length===1,'missing boundary');eq(matches[0],b,'boundary identity');
      out.direct_repository_boundaries=out.direct_repository_boundaries.filter(x=>x.module!==b.module);
    } else { need(matches.length===0,'boundary already present');out.direct_repository_boundaries.push(copy(b)); }
  }
  out.direct_repository_boundaries.sort((a,b)=>a.module<b.module?-1:a.module>b.module?1:0);
  need(out.direct_repository_boundaries.length===(inverse?31:33),'direct boundary count');
  const sourceBytes=out.owners.reduce((n,o)=>n+bytes(o.full_source),0);
  need(sourceBytes===to.source_utf8_bytes,'implementation byte total');
  if (!inverse) out[historyKey]=copy(d.history);
  for (const [key,h] of Object.entries(d.protected_sections)) need(sha256(j(out[key]))===h,'protected section changed '+key);
  eq(out.required_public,value.required_public,'required public set');
  eq(out.private_named_type_obligations,value.private_named_type_obligations,'private obligations');
  eq(out.generated_state_obligations,value.generated_state_obligations,'generated obligations');
  const changed=new Set(d.source_replacements.map(c=>c.module));
  for (const o of value.owners) if(!changed.has(o.module)) eq(out.owners.find(x=>x.module===o.module),o,'unrelated owner changed');
  const result=j(out);
  need(sha256(result)===to.sha256 && bytes(result)===to.utf8_bytes,'output integrity');
  return {inventory:out,text:result,summary:{sha256:to.sha256,utf8_bytes:to.utf8_bytes,source_utf8_bytes:sourceBytes,owners:15,required_public:45,material_bodies:7,named_private_types:14,fresh_roots:16,changed_owners:6,changed_public_proofs:4,changed_public_positions:2,changed_private_headers:2,material_source_rebindings:1,direct_boundaries:inverse?31:33,inverse}};
}
if (typeof module!=='undefined' && module.exports) module.exports={resolveCompactTopologySecondInventory,invertCompactTopologySecondInventory};
