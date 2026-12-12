function resolveForest45EleventhConsumerReadiness(inputText, deltaText, sha256) {
  "use strict";
  const check=(ok,message)=>{if(!ok)throw Error(message);};
  const copy=x=>JSON.parse(JSON.stringify(x));
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const utf8=s=>unescape(encodeURIComponent(s)).length;
  check(typeof inputText==="string"&&typeof deltaText==="string"&&typeof sha256==="function","exact input texts");
  check(sha256(inputText)==="cc6aca079b48a818975288143ae983c74fb68e181ddc902b59ce9117cf4efdd1","exact I11 core input");
  check(sha256(deltaText)==="4c9dd53bea8727f58377025a2d882c6a763e5e9f920da4edadd7413d7ee31659","exact bounded readiness delta");
  const base=JSON.parse(inputText),d=JSON.parse(deltaText),out=copy(base);
  check(d.schema==="b88d-forest45-eleventh-consumer-notation-readiness-delta-v1","schema");
  check(d.input_inventory.sha256===sha256(inputText)&&d.input_inventory.utf8_bytes===utf8(inputText),"input linkage");
  const fixed=[
    ["JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalCollaredConservation","540c7308410668280a6b7f9bc132902e021200e2","49bd2eb5aad2758be5b41b9aeb906c2088f2e352",1,3],
    ["JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalConservationExistence","becd5f5b90f2069e4c40008162bede4448ed6cd2","a52c9c1654f2e16d6045f2054468467fe200bc6b",2,6]
  ];
  check(base.modules.length===45&&base.required_public_declarations.length===138&&d.source_replacements.length===2,"scope");
  const names=new Set(fixed.map(x=>x[0])),before=new Map(base.modules.map(m=>[m.module,m]));
  check(new Set(d.source_replacements.map(r=>r.module)).size===2&&d.source_replacements.every(r=>names.has(r.module)),"fixed two owners");
  let publicRows=0,projections=0;
  for(const r of d.source_replacements){
    const f=fixed.find(x=>x[0]===r.module),old=before.get(r.module),m=out.modules.find(x=>x.module===r.module);
    check(old&&old.path===r.path&&old.sha===f[1]&&r.before_blob===f[1]&&r.after_blob===f[2],"source pair");
    check(old.source_sha256===r.before_source_sha256&&old.source_bytes===r.before_source_bytes&&r.lines===old.lines,"old metrics and unchanged lines");
    check(/^[0-9a-f]{64}$/.test(r.source_sha256)&&r.source_bytes===old.source_bytes+2*f[4]&&r.source_grouped_projections===f[4],"new source metrics");
    check(r.reviews.owner==="2d12d53fee7c99e3e177a749ba83e7a95d428a45"&&r.reviews.independent==="1162c3fbe6f4b1a84ae5e5ee5b72dc5503d8e520","paired source review");
    const oldPublic=base.required_public_declarations.filter(p=>p.module===r.module),bindings=new Map(r.public_bindings.map(p=>[p.name,p]));
    check(oldPublic.length===f[3]&&bindings.size===f[3]&&r.public_bindings.length===f[3],"complete public header bindings");
    for(const p of oldPublic){
      const b=bindings.get(p.name),next=out.required_public_declarations.find(q=>q.module===r.module&&q.name===p.name);
      check(b&&b.kind===p.kind&&b.line===p.line&&b.before_header_sha256===p.source_header_sha256&&sha256(p.source_header)===b.before_header_sha256,"old complete header and exact position");
      const n=(p.source_header.match(/\bWB\.(outgoingProfile|H|C)\b/g)||[]).length;
      const expected=p.source_header.replace(/\bWB\.(outgoingProfile|H|C)\b/g,"(WB).$1");
      check(n===3&&b.grouped_projections===n&&b.source_header===expected&&sha256(expected)===b.source_header_sha256,"exact parenthesized header");
      check(expected.replace(/\(WB\)\.(outgoingProfile|H|C)\b/g,"WB.$1")===p.source_header,"exact header inverse");
      next.source_blob=r.after_blob;next.source_header=expected;next.source_header_sha256=b.source_header_sha256;
      const restored=copy(next);
      for(const key of ["source_blob","source_header","source_header_sha256"])restored[key]=p[key];
      check(same(restored,p),"unlisted public record change");
      publicRows++;projections+=n;
    }
    check(r.material_bindings.length===0,"no material source bindings");
    for(const key of ["material_public_definitions_and_structure","material_private_definitions"])
      check(base[key].filter(p=>p.module===r.module).length===0,"no material definitions at these owners");
    m.sha=r.after_blob;m.source_sha256=r.source_sha256;m.source_bytes=r.source_bytes;m.git_blob_computed=r.after_blob;m.git_blob_matches=true;
    const restored=copy(m);
    for(const key of ["sha","source_sha256","source_bytes","git_blob_computed","git_blob_matches"])restored[key]=old[key];
    check(same(restored,old),"unlisted module metadata changed");
  }
  check(publicRows===3&&projections===9,"three exact headers/nine projections");
  out.counts.source_bytes=out.modules.reduce((n,m)=>n+m.source_bytes,0);
  check(base.counts.source_bytes===506051&&out.counts.source_bytes===506069&&d.scope.source_bytes_after===506069,"exact source bytes");
  check(d.scope.owners===45&&d.scope.public===138&&d.scope.material_bodies===34&&d.scope.generated_members===20&&d.scope.fresh_roots===46,"scope exact");
  const countInverse=copy(out.counts);countInverse.source_bytes=base.counts.source_bytes;
  check(same(countInverse,base.counts),"other counts changed");
  for(const m of out.modules)if(!names.has(m.module))check(same(m,before.get(m.module)),"other43 owners");
  check(same(out.required_public_declarations.map(p=>[p.module,p.name,p.kind,p.line]),base.required_public_declarations.map(p=>[p.module,p.name,p.kind,p.line])),"all public names/kinds/order/positions");
  for(const p of out.required_public_declarations)if(!names.has(p.module))
    check(same(p,base.required_public_declarations.find(q=>q.module===p.module&&q.name===p.name)),"other135 public records");
  const mutable=new Set(["counts","modules","required_public_declarations"]);
  for(const key of Object.keys(base))if(!mutable.has(key))check(same(base[key],out[key]),"prior history/control/dependency field "+key);
  check(d.provenance_key==="eleventh_consumer_notation_readiness"&&!Object.hasOwn(base,d.provenance_key),"new readiness key only");
  out.eleventh_consumer_notation_readiness={
    schema:d.schema,status:"Preventive public-header notation grouping; current forest candidate remains unaccepted.",
    input_inventory_sha256:d.input_inventory.sha256,bounded_delta_sha256:sha256(deltaText),expanded_inventory_published:false,
    source_replacements:d.source_replacements.map(r=>({module:r.module,before_blob:r.before_blob,after_blob:r.after_blob,reviews:r.reviews})),
    source_bytes:506069,grouped_projection_occurrences:9,public_source_rebindings:3,complete_public_header_token_changes:3,
    source_line_count_changes:0,public_position_changes:0,material_source_rebindings:0,
    all_prior_I11_history_and_control_records_exact:true,
    prior_observed_diagnostic_packet:d.prior_observed_diagnostic.packet,
    failure_at_these_consumers_claimed:false,compiler_acceptance:false,
    note:"The only additional source edits parenthesize nine WB notation projections in three public headers. All previous I11 metadata and the same audit/manifest/material/validator gates remain unchanged; the final actual source/control receipt must bind both added source identities."
  };
  check(Object.keys(out).length===Object.keys(base).length+1,"one new readiness field");
  const inverse=copy(out);
  for(const r of d.source_replacements){
    const m=inverse.modules.find(x=>x.module===r.module),old=before.get(r.module);
    for(const key of ["sha","source_sha256","source_bytes","git_blob_computed","git_blob_matches"])m[key]=old[key];
    for(const p of inverse.required_public_declarations.filter(p=>p.module===r.module)){
      const q=base.required_public_declarations.find(q=>q.module===p.module&&q.name===p.name);
      for(const key of ["source_blob","source_header","source_header_sha256"])p[key]=q[key];
    }
  }
  inverse.counts.source_bytes=base.counts.source_bytes;delete inverse.eleventh_consumer_notation_readiness;
  check(JSON.stringify(inverse,null,2)+"\n"===inputText,"complete exact inventory inverse");
  const text=JSON.stringify(out,null,2)+"\n",digest=sha256(text);
  check(digest==="37e57b77c64260a22c5d9449cbf296672776822ce73ee1b2aee60506c792781f"&&utf8(text)===574604,"exact expected output");
  return {inventory:out,text,sha256:digest,receipt:{
    schema:"b88d-forest45-eleventh-consumer-readiness-replay-v1",result:"PASS bounded source metadata only",
    input_inventory_sha256:sha256(inputText),delta_blob:"e17939c4eb820efb1597986b7405a095eab1fc22",delta_sha256:sha256(deltaText),
    output_inventory_sha256:digest,output_inventory_utf8_bytes:utf8(text),implementation_source_bytes:506069,
    changed_owners:2,untouched_owners:43,public_source_rebindings:3,changed_header_grouping_tokens:9,changed_complete_header_strings:3,
    changed_source_lines:0,changed_public_positions:0,material_source_rebindings:0,changed_material_bodies:0,
    exact_full_inventory_inverse:true,all_prior_I11_history_and_controls_exact:true,all_imports_and_dependency_bindings_exact:true,
    scope:{owners:45,public:138,material:34,generated:20,fresh:46},compiler_acceptance:false,expanded_inventory_published:false,
    failure_at_these_two_consumers_claimed:false,graph_recomputed:false,extra_fixtures:false
  }};
}
