(function(){
function utf8(s){const a=[];for(const ch of s){const x=ch.codePointAt(0);if(x<128)a.push(x);else if(x<2048)a.push(192|(x>>6),128|(x&63));else if(x<65536)a.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else a.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return a;}
function sha1Bytes(input){const b=input.slice(),n=b.length; b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/536870912),lo=(n*8)>>>0;for(const v of [hi,lo])for(let k=3;k>=0;k--)b.push((v>>>(k*8))&255);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;for(let i=0;i<b.length;i+=64){const w=new Uint32Array(80);for(let j=0;j<16;j++)w[j]=((b[i+4*j]<<24)|(b[i+4*j+1]<<16)|(b[i+4*j+2]<<8)|b[i+4*j+3])>>>0;for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let[a,c,d,e,f]=h;for(let j=0;j<80;j++){let fun,k;if(j<20){fun=(c&d)|((~c)&e);k=0x5a827999;}else if(j<40){fun=c^d^e;k=0x6ed9eba1;}else if(j<60){fun=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{fun=c^d^e;k=0xca62c1d6;}const t=(rot(a,5)+fun+f+k+w[j])>>>0;f=e;e=d;d=rot(c,30);c=a;a=t;}h=h.map((v,j)=>(v+[a,c,d,e,f][j])>>>0);}return h.map(x=>x.toString(16).padStart(8,"0")).join("");}
function sha1Utf8(s){return sha1Bytes(utf8(s));}
function gitBlobSha1(s){const b=utf8(s);return sha1Bytes(utf8("blob "+b.length+"\0").concat(b));}
return {sha1Utf8,gitBlobSha1};
})()
