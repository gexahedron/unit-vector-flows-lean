
function runReadbackDecoderTests() {
  let passed=0; const results=[];
  const test=(name, fn)=>{fn();passed++;results.push(name);};
  const check=(v,m)=>{if(!v)throw new Error(m);};
  const rejects=(f)=>{let ok=false;try{f();}catch(_){ok=true;}check(ok,"Expected rejection");};
  const canon=v => v===null || typeof v!=="object" ? JSON.stringify(v) :
    Array.isArray(v) ? "["+v.map(canon).join(",")+"]" :
    "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
  const frame=(tag,v)=>tag+" "+canon(v);
  const fixture=(body,start=0,end=body.length,allSha=sha256(body))=>{
    const row={path:"contracts/sample.json",bytes:body.length,sha256:allSha,start,end,whole_file:start===0&&end===body.length};
    const begin={schema:"relative-fredholm-readback-23c584/v1",request_sha256:"a".repeat(64),
      metadata:{"verification.json":"b".repeat(64),"evidence-files.json":"c".repeat(64)},
      files:[row],export_bytes:end-start,mathematical_acceptance:"pending independent review"};
    const list=[{tag:"FREDHOLM_READBACK_BEGIN",value:begin}];
    let count=0;
    for(let i=start;i<end;i+=8192){
      const part=body.slice(i,Math.min(i+8192,end));
      list.push({tag:"FREDHOLM_READBACK_CHUNK",value:{path:row.path,offset:i,bytes:part.length,sha256:sha256(part),base64:encodeReadbackBase64(part)}});count++;
    }
    list.push({tag:"FREDHOLM_READBACK_END",value:{...begin,chunks:count,transport_complete:true}});
    return {list,begin,row,log:list.map(x=>frame(x.tag,x.value)).join("\n")};
  };
  const logOf=a=>a.map(x=>frame(x.tag,x.value)).join("\n");
  const mutate=(f,fn)=>{const a=JSON.parse(JSON.stringify(f.list));fn(a);return logOf(a);};
  const content="xλ🙂y\n"+"A".repeat(20000),raw=utf8(content),f=fixture(raw);
  test("known hash and base64 vectors",()=>{
    check(sha256(utf8("abc"))==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad","SHA256");
    for(const [text,b64] of [["",""],["M","TQ=="],["Ma","TWE="],["Man","TWFu"]]){
      check(encodeReadbackBase64(utf8(text))===b64,"base64 encode");check(decodeReadbackUtf8(decodeReadbackBase64(b64))===text,"base64 decode");
    }
  });
  test("whole UTF-8 file with exact timestamps",()=>{
    const log=f.log.split("\n").map(x=>"2026-12-11T00:00:00.1234567Z "+x).join("\n");
    const got=parseFredholmReadback(log,{request_sha256:f.begin.request_sha256,metadata:f.begin.metadata,files:f.begin.files});
    check(got.chunks===3 && got.transport_complete && !got.mathematical_acceptance,"counts");
    check(decodeReadbackUtf8(got.files[0].content)===content,"UTF8");
  });
  test("empty complete file",()=>{const x=parseFredholmReadback(fixture(new Uint8Array()).log);check(x.chunks===0&&x.files[0].whole_file&&x.files[0].content.length===0,"empty");});
  test("missing begin",()=>rejects(()=>parseFredholmReadback(logOf(f.list.slice(1)))));
  test("missing end",()=>rejects(()=>parseFredholmReadback(logOf(f.list.slice(0,-1)))));
  test("duplicate begin",()=>rejects(()=>parseFredholmReadback(logOf([f.list[0],...f.list]))));
  test("missing chunk",()=>rejects(()=>parseFredholmReadback(logOf(f.list.filter((_,i)=>i!==2)))));
  test("duplicate chunk",()=>rejects(()=>parseFredholmReadback(logOf([f.list[0],f.list[1],...f.list.slice(1)]))));
  test("reordered chunks",()=>rejects(()=>parseFredholmReadback(logOf([f.list[0],f.list[2],f.list[1],...f.list.slice(3)]))));
  test("changed chunk hash",()=>rejects(()=>parseFredholmReadback(mutate(f,a=>a[1].value.sha256="d".repeat(64)))));
  test("changed bytes with old chunk digest",()=>rejects(()=>parseFredholmReadback(mutate(f,a=>a[1].value.base64="A"+a[1].value.base64.slice(1)))));
  test("complete file digest checked",()=>rejects(()=>parseFredholmReadback(fixture(raw,0,raw.length,"d".repeat(64)).log)));
  test("end identity mismatch",()=>rejects(()=>parseFredholmReadback(mutate(f,a=>a[a.length-1].value.request_sha256="d".repeat(64)))));
  test("external request pin mismatch",()=>rejects(()=>parseFredholmReadback(f.log,{request_sha256:"d".repeat(64)})));
  test("external metadata pin mismatch",()=>rejects(()=>parseFredholmReadback(f.log,{metadata:{...f.begin.metadata,"verification.json":"d".repeat(64)}})));
  test("unsafe range path",()=>rejects(()=>parseFredholmReadback(mutate(f,a=>{a[0].value.files[0].path="../sample";a[a.length-1].value.files[0].path="../sample";}))));
  test("wrong end chunk count",()=>rejects(()=>parseFredholmReadback(mutate(f,a=>a[a.length-1].value.chunks++))));
  test("wrong whole-file flag",()=>rejects(()=>parseFredholmReadback(mutate(f,a=>{a[0].value.files[0].whole_file=false;a[a.length-1].value.files[0].whole_file=false;}))));
  test("duplicate JSON keys rejected",()=>rejects(()=>parseFredholmReadback(f.log.replace('"bytes":8192','"bytes":8192,"bytes":8192'))));
  test("noncanonical base64 rejected",()=>rejects(()=>decodeReadbackBase64("Zh==")));
  test("invalid UTF-8 rejected without replacement",()=>{
    for(const values of [[0x80],[0xc0,0x80],[0xe0,0x80,0x80],[0xed,0xa0,0x80],[0xf4,0x90,0x80,0x80],[0xf0,0x9f],[0xe2,0x28,0xa1]])
      rejects(()=>decodeReadbackUtf8(new Uint8Array(values)));
  });
  test("partial fragments preserve split Unicode and need complete assembly",()=>{
    const small=utf8("xλ🙂y"),first=parseFredholmReadback(fixture(small,0,2).log).files[0],second=parseFredholmReadback(fixture(small,2,small.length).log).files[0];
    check(!first.whole_file&&!second.whole_file,"partial flags");
    rejects(()=>decodeReadbackUtf8(first.content)); rejects(()=>decodeReadbackUtf8(second.content));
    check(assembleReadbackFile([second,first],{...first,path:first.path,bytes:small.length}).text==="xλ🙂y","assembly");
    rejects(()=>assembleReadbackFile([first],first));
    rejects(()=>assembleReadbackFile([first,first,second],first));
    rejects(()=>assembleReadbackFile([{...first,content:small.slice(1,3)},second],first));
  });
  test("multiple complete sessions rejected as one export",()=>rejects(()=>parseFredholmReadback(f.log+"\n"+f.log)));
  return {passed,results,tests_are_transport_only:true};
}
