
function utf8(s) {
  const out=[];
  for(const ch of s) { const c=ch.codePointAt(0);
    if(c<128)out.push(c);
    else if(c<2048)out.push(192|(c>>>6),128|(c&63));
    else if(c<65536)out.push(224|(c>>>12),128|((c>>>6)&63),128|(c&63));
    else out.push(240|(c>>>18),128|((c>>>12)&63),128|((c>>>6)&63),128|(c&63));
  } return out;
}
function padded(input) {
  const a=Array.from(input), n=a.length; a.push(128);
  while(a.length%64!==56)a.push(0);
  const hi=Math.floor(n/536870912),lo=(n*8)>>>0;
  for(let i=3;i>=0;i--)a.push((hi>>>(i*8))&255);
  for(let i=3;i>=0;i--)a.push((lo>>>(i*8))&255);
  return a;
}
function hex32(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha256Bytes(input){
 const a=padded(input), K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19], R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let p=0;p<a.length;p+=64){
  const w=new Array(64);
  for(let i=0;i<16;i++){let q=p+i*4;w[i]=((a[q]<<24)|(a[q+1]<<16)|(a[q+2]<<8)|a[q+3])>>>0;}
  for(let i=16;i<64;i++){let x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(R(x,7)^R(x,18)^(x>>>3))+w[i-7]+(R(y,17)^R(y,19)^(y>>>10)))>>>0;}
  let [b,c,d,e,f,g,j,k]=h;
  for(let i=0;i<64;i++){const t1=(k+(R(f,6)^R(f,11)^R(f,25))+((f&g)^(~f&j))+K[i]+w[i])>>>0,t2=((R(b,2)^R(b,13)^R(b,22))+((b&c)^(b&d)^(c&d)))>>>0;k=j;j=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=b;b=(t1+t2)>>>0;}
  [b,c,d,e,f,g,j,k].forEach((x,i)=>h[i]=(h[i]+x)>>>0);
 }return hex32(h);
}
function sha1Bytes(input){
 const a=padded(input),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],L=(x,n)=>(x<<n)|(x>>>(32-n));
 for(let p=0;p<a.length;p+=64){
  const w=new Array(80);for(let i=0;i<16;i++){let q=p+i*4;w[i]=((a[q]<<24)|(a[q+1]<<16)|(a[q+2]<<8)|a[q+3])>>>0;}
  for(let i=16;i<80;i++)w[i]=L(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
  let [b,c,d,e,f]=h;
  for(let i=0;i<80;i++){let fn,k;if(i<20){fn=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){fn=c^d^e;k=0x6ed9eba1;}else if(i<60){fn=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{fn=c^d^e;k=0xca62c1d6;}const t=(L(b,5)+fn+f+k+w[i])>>>0;f=e;e=d;d=L(c,30)>>>0;c=b;b=t;}
  [b,c,d,e,f].forEach((x,i)=>h[i]=(h[i]+x)>>>0);
 }return hex32(h);
}
function identity(path,s){
 const b=utf8(s);
 return {path,bytes:b.length,sha256:sha256Bytes(b),gitBlobSha1:sha1Bytes(utf8("blob "+b.length+"\0").concat(b))};
}
