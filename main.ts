import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
const EV={e:'#VALUE!'},ED={e:'#DIV/0!'},ER={e:'#REF!'},EN={e:'#NAME?'},EA={e:'#N/A'},EU={e:'#NUM!'},EC={e:'#CIRC!'};
const isE=v=>!!v?.e;
const isN=v=>typeof v=='number';
const isS=v=>typeof v=='string';
const isB=v=>typeof v=='boolean';
const konst=s=>s[0]=="'"?s.slice(1):s=='TRUE'?true:s=='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
const NRE=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
const toN=v=>{if(isN(v))return v;if(v===null)return 0;if(isE(v))return v;if(isB(v))return v?1:0;const m=NRE.exec(v);return m?m[2]=='%'?+m[1]/100:+m[1]:EV};
const toT=v=>isS(v)?v:v===null?'':isE(v)?v:isB(v)?(v?'TRUE':'FALSE'):v==0?'0':''+ +v.toPrecision(15);
const toB=v=>isB(v)||isE(v)?v:v===null?false:isN(v)?v!=0:v.toUpperCase()=='TRUE'?true:v.toUpperCase()=='FALSE'?false:EV;
const rnk=v=>isN(v)?0:isS(v)?1:2;
const ord=(a,b)=>{if(a===null)a=isN(b)?0:isS(b)?'':false;if(b===null)b=isN(a)?0:isS(a)?'':false;const x=rnk(a),y=rnk(b);if(x!=y)return x<y?-1:1;if(x==1){a=a.toLowerCase();b=b.toLowerCase()}return a<b?-1:a>b?1:0};
const fin=x=>Number.isFinite(x)?x:EU;
const TRE=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![\w.(])|([A-Za-z_][\w.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const toks=s=>{s=s.trim();const o=[];let a=0;while(a<s.length){TRE.lastIndex=a;const m=TRE.exec(s),g=m[1]?1:m[2]?2:m[3]?3:m[4]?4:5;a=TRE.lastIndex;o.push([g-1,g==1?+m[1]:g==2?m[2].slice(1,-1).replaceAll('""','"'):g==3?m[3].replaceAll('$',''):g==4?m[4].toUpperCase():m[5]])}return o};
const cr=s=>[s.charCodeAt(0)-64,+s.slice(1)];
const parse=s=>{
const t=toks(s),S=[],Q=[];
let i=0;
const T=()=>i<t.length&&t[i][0]==4;
const O=v=>T()&&t[i][1]==v;
const OPS=[['=','<>','<','>','<=','>='],['&'],['+','-'],['*','/'],['^']];
const L2=d=>{if(d>4)return pct();let a=L2(d+1);while(T()&&OPS[d].includes(t[i][1]))a=[7,t[i++][1],a,L2(d+1)];return a};
const pct=()=>{let a=un();while(O('%')){i++;a=[5,'%',a]}return a};
const un=()=>O('-')||O('+')?[5,t[i++][1],un()]:prim();
const prim=()=>{
const x=t[i++];
if(x[0]<2)return[0,x[1]];
if(x[0]==2){const p=x[1].split(':'),a=cr(p[0]);if(p.length<2){const n=[1,a[0],a[1]];S.push(n);return n}const b=cr(p[1]),n=[2,Math.min(a[0],b[0]),Math.min(a[1],b[1]),Math.max(a[0],b[0]),Math.max(a[1],b[1])];Q.push(n);return n}
if(x[0]==3){if(O('(')){i++;const A=[];if(!O(')')){A.push(L2(0));while(O(',')){i++;A.push(L2(0))}}i++;return[4,x[1],A]}return x[1]=='TRUE'||x[1]=='FALSE'?[0,x[1]=='TRUE']:[3,x[1]]}
const e=L2(0);i++;return e};
return[L2(0),S,Q]};
const sheet=wb=>{
const at=new Map();
for(const cl of wb){const p=cl.content[0]=='='?parse(cl.content.slice(1)):null;at.set(cl.r*32+cl.c,{c:cl.c,r:cl.r,f:!!p,a:p?p[0]:null,s:p?p[1]:null,q:p?p[2]:null,v:p?undefined:konst(cl.content)})}
const F=[...at.values()].filter(x=>x.f),D=new Map();
for(const f of F){const o=new Set();for(const g of f.s){const h=at.get(g[2]*32+g[1]);if(h?.f)o.add(h)}for(const rc of f.q)for(const g of F)if(g.c>=rc[1]&&g.c<=rc[3]&&g.r>=rc[2]&&g.r<=rc[4])o.add(g);D.set(f,o)}
const C=new Set();
for(const f of F){const sn=new Set(),st=[...D.get(f)];while(st.length){const x=st.pop();if(x===f){C.add(f);break}if(sn.has(x))continue;sn.add(x);for(const y of D.get(x))st.push(y)}}
const cv=(c,r)=>{const x=at.get(r*32+c);if(!x)return null;if(!x.f)return x.v;if(C.has(x))return EC;if(x.v===undefined){const v=ev(x.a);x.v=v===null?0:v}return x.v};
const rq=n=>n[0]==2?[n[1],n[2],n[3],n[4],n[3]-n[1]+1,n[4]-n[2]+1]:n[0]==1?[n[1],n[2],n[1],n[2],1,1]:null;
const cs=q=>{const o=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)o.push(cv(c,r));return o};
const nums=A=>{const o=[];for(const a of A){const q=rq(a);if(q)for(const v of cs(q)){if(isE(v))return v;if(isN(v))o.push(v)}else{const v=toN(ev(a));if(isE(v))return v;o.push(v)}}return o};
const look=(v,l,t)=>{let f=-1;for(let k=0;k<l.length;k++){const x=l[k];if(x===null||isE(x)||rnk(x)!=rnk(v))continue;const o=ord(x,v);if(t==0){if(o==0)return k}else if(t==1?o<=0:o>=0)f=k;else break}return f};
const wh=v=>isE(v)?v:Math.trunc(v);
const wn=(A,i)=>wh(toN(ev(A[i])));
const ck=(A,lo,hi)=>A.length<lo||A.length>hi;
const side=(A,l)=>{if(ck(A,1,2))return EV;const t=toT(ev(A[0]));if(isE(t))return t;const n=A.length==2?wn(A,1):1;return isE(n)?n:n<0?EV:l?t.slice(0,n):n==0?'':t.slice(-n)};
const part=(A,k)=>{if(A.length!=1)return EV;let n=toN(ev(A[0]));if(isE(n))return n;n=Math.floor(n);if(n<61||n>2958465)return EU;const s=new Date((n-25569)*864e5).toISOString();return[+s.slice(0,4),+s.slice(5,7),+s.slice(8,10)][k]};
const agg=(A,k)=>{const xs=nums(A);if(isE(xs))return xs;if(!xs.length)return k==1?ED:0;let s=0,m=xs[0],M=xs[0];for(const x of xs){s+=x;if(x<m)m=x;if(x>M)M=x}return k==0?fin(s):k==1?fin(s/xs.length):k==2?m:M};
const lk=(A,lo,hi)=>{if(ck(A,lo,hi))return EV;const v=ev(A[0]);if(isE(v))return v;if(v===null)return EA;const q=rq(A[1]);return q?[v,q]:EV};
const FN={
SUM:A=>agg(A,0),AVERAGE:A=>agg(A,1),MIN:A=>agg(A,2),MAX:A=>agg(A,3),
COUNT:A=>{let n=0;for(const a of A){const q=rq(a);if(q){for(const v of cs(q))if(isN(v))n++;continue}const v=ev(a);if(isN(v))n++;else if(isB(v)||(isS(v)&&!isE(toN(v))))n++}return n},
IF:A=>{if(ck(A,2,3))return EV;const c=toB(ev(A[0]));return isE(c)?c:c?ev(A[1]):A.length==3?ev(A[2]):false},
VLOOKUP:A=>{const z=lk(A,3,4);if(isE(z))return z;const v=z[0],q=z[1],col=wn(A,2);if(isE(col))return col;const ap=A.length==4?toB(ev(A[3])):true;if(isE(ap))return ap;if(col<1)return EV;if(col>q[4])return ER;const k=look(v,cs([q[0],q[1],q[0],q[3]]),ap?1:0);return k<0?EA:cv(q[0]+col-1,q[1]+k)},
INDEX:A=>{if(ck(A,2,3))return EV;const q=rq(A[0]);if(!q)return EV;let row=wn(A,1);if(isE(row))return row;let col=1;if(A.length==3){col=wn(A,2);if(isE(col))return col}else if(q[5]==1&&q[4]>1){col=row;row=1}return row<1||col<1?EV:row>q[5]||col>q[4]?ER:cv(q[0]+col-1,q[1]+row-1)},
MATCH:A=>{const z=lk(A,2,3);if(isE(z))return z;const v=z[0],q=z[1];let t=1;if(A.length==3){t=wn(A,2);if(isE(t))return t;t=Math.sign(t)}if(q[5]>1&&q[4]>1)return EA;const k=look(v,cs(q),t);return k<0?EA:k+1},
CONCAT:A=>{let s='';for(const a of A){const q=rq(a);for(const v of q?cs(q):[ev(a)]){const t=toT(v);if(isE(t))return t;s+=t}}return s},
LEFT:A=>side(A,1),RIGHT:A=>side(A,0),
LEN:A=>{if(A.length!=1)return EV;const t=toT(ev(A[0]));return isE(t)?t:t.length},
DATE:A=>{if(A.length!=3)return EV;const p=[];for(const a of A){const x=wh(toN(ev(a)));if(isE(x))return x;p.push(x)}if(p[0]<1900||p[0]>9999)return EU;const m=p[0]*12+p[1]-1,y=Math.floor(m/12),s=Date.UTC(y,m-y*12,1)/864e5+p[2]+25568;return s<61||s>2958465?EU:s},
YEAR:A=>part(A,0),MONTH:A=>part(A,1),DAY:A=>part(A,2)};
const ev=n=>{switch(n[0]){case 0:return n[1];case 1:return cv(n[1],n[2]);case 2:return EV;case 3:return EN;case 5:{const v=ev(n[2]),x=n[1]=='+'?v:toN(v);return isE(x)?x:n[1]=='%'?x/100:n[1]=='+'?x:x==0?0:-x}case 4:return FN[n[1]]?FN[n[1]](n[2]):EN;default:return bin(n[1],ev(n[2]),ev(n[3]))}};
const bin=(op,a,b)=>{if(op=='&'){const s=toT(a);if(isE(s))return s;const t=toT(b);return isE(t)?t:s+t}if('+-*/^'.includes(op)){const x=toN(a);if(isE(x))return x;const y=toN(b);if(isE(y))return y;if(op=='/')return y==0?ED:fin(x/y);if(op=='^'){if(x==0)return y==0?EU:y<0?ED:0;const p=Math.pow(x,y);return p!=p?EU:fin(p)}return fin(op=='+'?x+y:op=='-'?x-y:x*y)}if(isE(a))return a;if(isE(b))return b;const o=ord(a,b);return op=='='?o==0:op=='<>'?o!=0:op=='<'?o<0:op=='>'?o>0:op=='<='?o<=0:o>=0};
return cv};
const fmt=v=>isE(v)?v.e:isB(v)?(v?'TRUE':'FALSE'):isS(v)?JSON.stringify(v):v===null?'0':''+v;
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
for(const id of readdirSync(I)){const wb=[];for(const ln of readFileSync(I+'/'+id+'/workbook.txt','utf8').split('\n')){if(!ln)continue;const t=ln.indexOf('\t');wb.push({c:ln.charCodeAt(0)-64,r:+ln.slice(1,t),n:ln.slice(0,t),content:ln.slice(t+1)})}const sh=sheet(wb);let out='';for(const cl of wb)if(cl.content[0]=='=')out+=cl.n+'\t'+fmt(sh(cl.c,cl.r))+'\n';mkdirSync(O+'/'+id,{recursive:true});writeFileSync(O+'/'+id+'/values.txt',out)}
