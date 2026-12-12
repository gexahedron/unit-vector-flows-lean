'use strict';

// Pure four-owner T3 metadata transform; no I/O, dispatch, source fetching or ref mutation.
// Inventory serializations are exact JSON.stringify results without a terminal LF.
function resolveCompactTopologyThirdInventory(inputText,deltaText,sha256){
  return compactTopologyThirdTransform(inputText,deltaText,sha256,false);
}
function invertCompactTopologyThirdInventory(outputText,deltaText,sha256){
  return compactTopologyThirdTransform(outputText,deltaText,sha256,true);
}
function compactTopologyThirdTransform(text,deltaText,sha256,inverse){
  const need=(b,m)=>{if(!b)throw new Error('compact-topology-third: '+m)};
  const j=JSON.stringify,eq=(a,b,m)=>need(j(a)===j(b),m),copy=x=>JSON.parse(j(x));
  const bytes=s=>unescape(encodeURIComponent(s)).length,count=(s,t)=>s.split(t).length-1;
  const atLine=(s,t)=>{need(count(s,t)===1,'unique declaration');return s.slice(0,s.indexOf(t)).split('\n').length};
  const imports=s=>s.split('\n').filter(l=>/^(?:public )?import(?: all)? /.test(l));
  const controls=s=>s.split('\n').filter(l=>/^(?:set_option|#guard_msgs|#print axioms)/.test(l));
  const replace=(s,edits,required)=>{
    for(const e of edits){need(typeof e.before==='string'&&e.before.length>0&&typeof e.after==='string'&&e.after.length>0,'edit strings');const n=count(s,e.before);need(required?n===1:n===0||n===1,'missing or nonunique edit');if(n)s=s.replace(e.before,e.after)}
    return s;
  };
  need(sha256(deltaText)==='2e9c27416260566d5d612efe8b379eec600426f95e7037b1639c57325ad73d29','fixed delta hash');
  const d=JSON.parse(deltaText),value=JSON.parse(text);
  need(j(value)===text,'canonical inventory serialization');
  need(d.schema==='continuation-class-compact-topology-third-inventory-delta/v1','delta schema');
  need(d.input.sha256==='9c61e77648a075a35b3c55ac36175e060244c426ac173558d0167b040d50331e'&&d.input.utf8_bytes===366067&&d.input.source_utf8_bytes===137875,'fixed T2 input');
  const from=inverse?d.output:d.input,to=inverse?d.input:d.output;
  need(sha256(text)===from.sha256&&bytes(text)===from.utf8_bytes,'input integrity');
  eq(value.scope,d.scope,'scope');
  need(value.owners.length===15&&value.required_public.length===45&&value.material_body_obligations.length===7&&value.private_named_type_obligations.length===14,'scope counts');
  need(value.scope.planned_owned_fresh_sources_with_audit===16,'fresh roots');
  need(value.owners.reduce((n,o)=>n+o.public_declarations.length,0)===45&&value.owners.reduce((n,o)=>n+o.private_declarations.length,0)===14,'authored declaration counts');
  const allowed={
    CompactOriginalFrozenClassReadback:['04dd250c6ff4b82cb693c7070d68a9f831c6c828','d0e40f6fe81ed0238bd79b7f5f859635c94f85b6'],
    CompactOriginalNeckReadback:['107d46bc5e03bbb8be33b3759b1d90862a646898','4eea8663a68269b84902c0ed022ec93a9791d1e2'],
    CompactOriginalForestClassSewing:['abef30596e5cd58c7b019beb3146935ca83a7f7f','248bc77f937d744159d778626a7bbeb421242048'],
    CompactOriginalConstructedForestConservation:['75e3024ca1d9654f0cc7f36a2218fbf3c34e938d','8a2ed3b331152e34b629151d57af33d3ef351e62']
  };
  need(d.source_replacements.length===4&&new Set(d.source_replacements.map(r=>r.module)).size===4,'four unique owners');
  const out=copy(value),historyKey='third_topology_compile_repairs';
  need(Object.keys(d.protected_sections).length===22,'twenty-two protected sections');
  for(const[k,h]of Object.entries(d.protected_sections))need(k in value&&sha256(j(value[k]))===h,'protected input '+k);
  if(inverse){eq(out[historyKey],d.history,'history');delete out[historyKey]}else need(!(historyKey in out),'history exists');
  let publicCount=0,privateCount=0,publicProofChanges=0,privateProofChanges=0,publicPositions=0,privatePositions=0;
  for(const c of d.source_replacements){
    const short=c.module.split('.').pop();
    need(c.module==='JainFirst.Unconditional.ContinuationLevelClass.'+short&&short in allowed,'allowed owner');
    eq([c.before_blob,c.after_blob],allowed[short],'source pair');
    const rows=out.owners.filter(o=>o.module===c.module);need(rows.length===1,'unique owner');const o=rows[0];
    need(o.path===c.path,'path');
    const before=inverse?'after':'before',after=inverse?'before':'after';
    need(o.blob_sha===c[before+'_blob']&&o.source_character_count===c[before+'_utf16'],'stored source identity');
    const old=o.full_source;
    need(sha256(old)===c[before+'_sha256']&&bytes(old)===c[before+'_utf8_bytes']&&old.length===c[before+'_utf16']&&old.trimEnd().split('\n').length===c[before+'_physical_lines'],'source metrics');
    const edits=inverse?c.replacements.slice().reverse().map(e=>({before:e.after,after:e.before})):c.replacements;
    const source=replace(old,edits,true);
    need(sha256(source)===c[after+'_sha256']&&bytes(source)===c[after+'_utf8_bytes']&&source.length===c[after+'_utf16']&&source.trimEnd().split('\n').length===c[after+'_physical_lines'],'new source metrics');
    eq(o.imports,c.imports,'stored imports');eq(imports(old),c.imports,'old imports');eq(imports(source),c.imports,'new imports');
    eq(controls(old),controls(source),'controls');need(sha256(j(controls(old)))===c.controls_sha256,'control hash');
    for(const[visibility,key]of[['public','public_declarations'],['private','private_declarations']]){
      const expected=c.declarations.filter(r=>r.visibility===visibility);need(expected.length===o[key].length,'complete declaration coverage');
      for(const decl of o[key]){
        const found=expected.filter(r=>r.name===decl.name);need(found.length===1,'unique declaration');const r=found[0];
        need(decl.line===r[before+'_line']&&atLine(old,decl.full_source_declaration)===decl.line,'old declaration position');
        need(sha256(decl.source_header)===r.header_sha256&&sha256(decl.full_source_declaration)===r[before+'_declaration_sha256'],'old declaration hash');
        const full=replace(decl.full_source_declaration,edits,false),header=replace(decl.source_header,edits,false),position=atLine(source,full);
        need(header===decl.source_header&&sha256(header)===r.header_sha256,'header changed');
        need(sha256(full)===r[after+'_declaration_sha256']&&position===r[after+'_line'],'new declaration hash or position');
        need(!('material_definition_body'in decl),'unexpected affected material');
        if(visibility==='public'){publicCount++;publicProofChanges+=Number(full!==decl.full_source_declaration);publicPositions+=Number(position!==decl.line)}
        else{
          privateCount++;privateProofChanges+=Number(full!==decl.full_source_declaration);privatePositions+=Number(position!==decl.line);
          if(full!==decl.full_source_declaration)need(short==='CompactOriginalForestClassSewing'&&decl.source_name==='compact_fixed_pair_square_retracts','private proof scope');
        }
        need(r.header_unchanged===true&&r.proof_changed===(full!==decl.full_source_declaration),'declared change classification');
        decl.full_source_declaration=full;decl.line=position;
      }
    }
    o.full_source=source;o.blob_sha=c[after+'_blob'];o.source_character_count=source.length;
  }
  need(publicCount===8&&privateCount===3&&publicProofChanges===4&&privateProofChanges===1&&publicPositions===2&&privatePositions===0,'bounded declaration deltas');
  const sourceBytes=out.owners.reduce((n,o)=>n+bytes(o.full_source),0);need(sourceBytes===to.source_utf8_bytes,'implementation bytes');
  if(!inverse)out[historyKey]=copy(d.history);
  for(const[k,h]of Object.entries(d.protected_sections))need(sha256(j(out[k]))===h,'protected output '+k);
  const changed=new Set(d.source_replacements.map(c=>c.module));for(const o of value.owners)if(!changed.has(o.module))eq(out.owners.find(x=>x.module===o.module),o,'other owner changed');
  const result=j(out);need(sha256(result)===to.sha256&&bytes(result)===to.utf8_bytes,'output integrity');
  return{inventory:out,text:result,summary:{sha256:to.sha256,utf8_bytes:to.utf8_bytes,source_utf8_bytes:sourceBytes,owners:15,required_public:45,material_bodies:7,named_private_types:14,fresh_roots:16,changed_owners:4,changed_public_proofs:4,changed_private_proofs:1,changed_public_positions:2,changed_private_positions:0,changed_headers:0,material_source_rebindings:0,direct_boundaries:33,inverse}};
}
if(typeof module!=='undefined'&&module.exports)module.exports={resolveCompactTopologyThirdInventory,invertCompactTopologyThirdInventory};
