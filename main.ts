import*as fs from'node:fs';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const M=Math,C={},E=(c)=>C[c]??(C[c]={e:c}),X=(v)=>v!==null&&typeof v=='object'&&typeof v.e=='string';
const V='#VALUE!',N='#NUM!',D='#DIV/0!',R='#REF!',A='#N/A';
const eV=E(V),eN=E(N),eD=E(D),eR=E(R),eA=E(A);
const isN=(v)=>typeof v=='number',isS=(v)=>typeof v=='string',isB=(v)=>typeof v=='boolean';
const fin=(x)=>(isFinite(x)?x:eN),cnt=(a,l,h)=>a.length>=l&&a.length<=h;
const TR=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const toks=(s)=>{const o=[];
let a=0;
while(a<s.length){TR.lastIndex=a;const m=TR.exec(s);if(!m)break;a=TR.lastIndex;o.push(m);}return o;
};
const rng=(s)=>{const g=s.replaceAll('$','').split(':').map((x)=>[x.charCodeAt(0)-64,+x.slice(1)]);
if(g.length==1)return g[0];
const[a,b]=g;
return[0,1,2,3].map((j)=>(j<2?M.min:M.max)(a[j%2],b[j%2]));
};
const konst=(s)=>(s[0]=="'"?s.slice(1):s=='TRUE'?true:s=='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s);
const dfc=(y,m,d)=>Date.UTC(y,m-1,d)/864e5;
const cfd=(z)=>{const d=new Date(z*864e5);
return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()];
};
const EP=-25569;
const sheetOf=(cs)=>{const at=new Map();
for(const c of cs)at.set(c.r*32+c.c,c);
const forms=cs.filter((x)=>x.t[0]=='='),deps=new Map();
for(const f of forms){const o=new Set();for(const m of toks(f.t.slice(1))){if(m[3]===undefined)continue;const g=rng(m[3]);if(g.length==2){const y=at.get(g[1]*32+g[0]);if(y&&y.t[0]=='=')o.add(y);
}else for(const y of forms)if(y.c>=g[0]&&y.c<=g[2]&&y.r>=g[1]&&y.r<=g[3])o.add(y);}deps.set(f,o);}const circ=new Set();
for(const f of forms){const seen=new Set(),stack=[...deps.get(f)];while(stack.length){const w=stack.pop();if(w===f){circ.add(f);break;}if(seen.has(w))continue;seen.add(w);for(const x of deps.get(w))stack.push(x);
}}const cv=(c,r)=>{const x=at.get(r*32+c);if(!x)return null;if(x.t[0]!='=')return x.v;if(circ.has(x))return E('#CIRC!');if(x.v===undefined){const v=val(pev(x.t.slice(1)));x.v=v===null?0:v;
}return x.v;};
const NRE=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/,toN=(v)=>{if(isN(v))return v;if(v===null)return 0;if(X(v))return v;if(isB(v))return v?1:0;const m=NRE.exec(v);
return m===null?eV:m[2]?+m[1]/100:+m[1];};
const toT=(v)=>(isS(v)?v:v===null?'':X(v)?v:isB(v)?(v?'TRUE':'FALSE'):String(+v.toPrecision(15)));
const toB=(v)=>{if(isB(v))return v;if(X(v))return v;if(v===null)return false;if(isN(v))return v!==0;return({TRUE:true,FALSE:false})[v.toUpperCase()]??eV;};
const rk=(v)=>(isN(v)?0:isS(v)?1:2),bd=(v,o)=>(v===null?(o===null?0:isN(o)?0:isS(o)?'':false):v);
const ord=(a,b)=>{a=bd(a,b);b=bd(b,a);const x=rk(a),y=rk(b);if(x!==y)return x<y?-1:1;if(x==1){const p=a.toLowerCase(),q=b.toLowerCase();return p<q?-1:p>q?1:0;}const p=+a,q=+b;return p<q?-1:p>q?1:0;
};
const val=(x)=>(Array.isArray(x)?(x.length==2?cv(x[0],x[1]):eV):x);
const rect=(n)=>(Array.isArray(n)?(n.length==2?[n[0],n[1],n[0],n[1]]:n):null),cof=(q)=>{const o=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)o.push(cv(c,r));return o;};
const tn=(x)=>toN(val(x)),wi=(x)=>{const v=tn(x);return X(v)?v:M.trunc(v);};
const fold=(as,f)=>{for(const a of as){const q=rect(a);for(const v of q?cof(q):[tn(a)]){if(X(v))return v;if(!q||isN(v))f(v);}}};
const look=(v,l,t)=>{let f=-1;for(let k=0;k<l.length;k++){const x=l[k];if(x===null||X(x)||rk(x)!=rk(v))continue;const o=ord(x,v);if(t==0){if(o==0)return k;}else if(t==1?o<=0:o>=0)f=k;
else break;}return f;};
const side=(a,l)=>{if(!cnt(a,1,2))return eV;const t=toT(val(a[0]));if(X(t))return t;const n=a.length==2?wi(a[1]):1;if(X(n))return n;if(n<0)return eV;return l?t.slice(0,n):n?t.slice(-n):'';
};
const part=(a,k)=>{if(!cnt(a,1,1))return eV;let n=tn(a[0]);if(X(n))return n;n=M.floor(n);return n<61||n>2958465?eN:cfd(n+EP)[k];};
const F={SUM(a){let s=0;const z=fold(a,(x)=>s+=x);return X(z)?z:fin(s);},
AVERAGE(a){let s=0,n=0;const z=fold(a,(x)=>{s+=x;n++;});return X(z)?z:n?fin(s/n):eD;},
MIN(a){let m;const z=fold(a,(x)=>{if(m===undefined||x<m)m=x;});return X(z)?z:m??0;},
MAX(a){let m;const z=fold(a,(x)=>{if(m===undefined||x>m)m=x;});return X(z)?z:m??0;},
COUNT(a){let n=0;for(const x of a){const q=rect(x);if(q){for(const v of cof(q))if(isN(v))n++;continue;}const v=val(x);if(isN(v)||isB(v)||(isS(v)&&!X(toN(v))))n++;}return n;},
IF(a){if(!cnt(a,2,3))return eV;const c=toB(val(a[0]));return X(c)?c:val(c?a[1]:a.length==3?a[2]:false);},
VLOOKUP(a){if(!cnt(a,3,4))return eV;const v=val(a[0]);if(X(v))return v;if(v===null)return eA;const q=rect(a[1]);if(!q)return eV;const col=wi(a[2]);if(X(col))return col;const ap=a.length==4?toB(val(a[3])):true;
if(X(ap))return ap;if(col<1)return eV;if(col>q[2]-q[0]+1)return eR;const k=look(v,cof([q[0],q[1],q[0],q[3]]),ap?1:0);return k<0?eA:cv(q[0]+col-1,q[1]+k);},
INDEX(a){if(!cnt(a,2,3))return eV;const q=rect(a[0]);if(!q)return eV;let row=wi(a[1]);if(X(row))return row;let col=1;if(a.length==3){col=wi(a[2]);if(X(col))return col;}else if(q[1]==q[3]&&q[2]>q[0])[col,row]=[row,1];
if(row<1||col<1)return eV;if(row>q[3]-q[1]+1||col>q[2]-q[0]+1)return eR;return cv(q[0]+col-1,q[1]+row-1);},
MATCH(a){if(!cnt(a,2,3))return eV;const v=val(a[0]);if(X(v))return v;if(v===null)return eA;const q=rect(a[1]);if(!q)return eV;let t=1;if(a.length==3){t=wi(a[2]);if(X(t))return t;t=M.sign(t);
}if(q[1]!==q[3]&&q[0]!==q[2])return eA;const k=look(v,cof(q),t);return k<0?eA:k+1;},
CONCAT(a){let s='';for(const x of a){const q=rect(x);for(const v of q?cof(q):[val(x)]){const t=toT(v);if(X(t))return t;s+=t;}}return s;},
LEFT(a){return side(a,1);},
RIGHT(a){return side(a,0);},
LEN(a){if(!cnt(a,1,1))return eV;const t=toT(val(a[0]));return X(t)?t:t.length;},
DATE(a){if(!cnt(a,3,3))return eV;const p=a.map(wi),bad=p.find(X);if(bad)return bad;const[y,m,d]=p;if(y<1900||y>9999)return eN;const s=dfc(y,m,d)-EP;return s>=61&&s<=2958465?s:eN;},
YEAR(a){return part(a,0);},
MONTH(a){return part(a,1);},
DAY(a){return part(a,2);},
};
const bin=(op,a,b)=>{a=val(a);b=val(b);if(op=='&'){const s=toT(a);if(X(s))return s;const t=toT(b);return X(t)?t:s+t;}if('+-*/^'.includes(op)){const x=toN(a);if(X(x))return x;const y=toN(b);
if(X(y))return y;if(op=='/')return y==0?eD:fin(x/y);if(op=='^'){if(x==0&&y==0)return eN;if(x==0&&y<0)return eD;return fin(M.pow(x,y));}return fin(op=='+'?x+y:op=='-'?x-y:x*y);}if(X(a))return a;
if(X(b))return b;const o=ord(a,b);return({'=':o==0,'<>':o!==0,'<':o<0,'>':o>0,'<=':o<=0,'>=':o>=0})[op];};
const pr=(o)=>(!o||o==')'||o==','?0:o=='&'?2:'+-'.includes(o)?3:'*/'.includes(o)?4:o=='^'?5:1);
const pev=(src)=>{const t=toks(src);let i=0;const op=(v)=>t[i]!==undefined&&t[i][5]==v;const expr=(m)=>{let a=un();while(t[i]!==undefined&&pr(t[i][5])>=m){const o=t[i++][5];a=bin(o,a,expr(pr(o)+1));
}return a;};const un=()=>{let a;if(op('-')||op('+')){if(t[i++][5]=='-'){a=tn(un());a=X(a)?a:a==0?0:-a;}else a=val(un());}else a=prim();while(op('%')){i++;a=tn(a);a=X(a)?a:a/100;}return a;
};const prim=()=>{const q=t[i++];if(q[1]!==undefined)return+q[1];if(q[2]!==undefined)return q[2].slice(1,-1).replaceAll('""','"');if(q[3]!==undefined)return rng(q[3]);if(q[4]!==undefined){const w=q[4].toUpperCase();
if(op('(')){i++;const g=[];if(!op(')')){g.push(expr(1));while(op(',')){i++;g.push(expr(1));}}i++;return F[w]?F[w](g):E('#NAME?');}return w=='TRUE'?true:w=='FALSE'?false:E('#NAME?');
}const e=expr(1);i++;return e;};return expr(1);};
return cv;
};
const fmt=(v)=>(X(v)?v.e:isB(v)?(v?'TRUE':'FALSE'):isS(v)?JSON.stringify(v):String(v));
for(const id of fs.readdirSync(I).sort()){const cs=[];
for(const ln of fs.readFileSync(I+'/'+id+'/workbook.txt','utf8').split('\n')){if(!ln)continue;const t=ln.indexOf('\t'),rf=ln.slice(0,t),tx=ln.slice(t+1);cs.push({ref:rf,c:rf.charCodeAt(0)-64,r:+rf.slice(1),t:tx,v:tx[0]=='='?undefined:konst(tx)});
}const cv=sheetOf(cs);
fs.mkdirSync(O+'/'+id,{recursive:true});
fs.writeFileSync(O+'/'+id+'/values.txt',cs.filter((x)=>x.t[0]=='=').map((x)=>x.ref+'\t'+fmt(cv(x.c,x.r))+'\n').join(''));
}
