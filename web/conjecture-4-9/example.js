'use strict';
// All computations are local and on small integers.
(function(){
const el=id=>document.getElementById(id);
const gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b);
const mod=(a,b)=>(a%b+b)%b;
function factor(a){
 const f=[];
 for(let i=3;i*i<=a;i+=2){while(a%i===0){f.push(i);a/=i}}
 if(a>1)f.push(a);
 return f;
}
function symbol(n,d){
 if(!(d>0&&d%2===1))throw Error('Jacobi denominator');
 let v=1;
 for(const p of factor(d)){
   if(n%p===0)return 0;
   let found=false;
   for(let t=1;t<=(p-1)/2;t++)if(mod(t*t-n,p)===0){found=true;break}
   v*=found?1:-1;
 }
 return v;
}
function inv(a,n){
 for(let b=1;b<n;b++)if((a*b)%n===1)return b;
 throw Error('Undefined inverse');
}
function points(r){
 const c=66/r, ans=[];
 for(let y=1;y<=6;y++)for(let x=1;x<=14;x++){
   const u=r*x*x+c*y*y;
   if(gcd(x,y)!==1||gcd(u,66)!==1)continue;
   for(let F=1;2*F*F<u;F++){
      const E=Math.sqrt(u-2*F*F);
      if(!Number.isInteger(E)||gcd(E,F)!==1)continue;
      const z=mod(E*inv(F,u),u),n=mod(-5+2*z,u);
      const j=symbol(n,u),a=symbol(r,5),b=symbol(c,5);
      if(!factor(u).every(p=>symbol(p,33)===1&&symbol(-2,p)===1))throw Error('Outside U');
      if(j!==a||j!==b||Math.abs(j)!==1||mod(z*z+2,u)!==0)throw Error('Symbol mismatch');
      ans.push({x,y,u,r,c,E,F,z,n,j,a,b});break;
   }
 }
 return ans.sort((a,b)=>a.u-b.u||a.x-b.x);
}
const X=x=>21+30*x,Y=y=>210-30*y;
let rows=[],index=0;
function draw(){
 const {x,y,u,r,c}=rows[index];
 const grid='#426072',soft='#a5bdcc',gold='#ffbf77';
 let str='<defs><clipPath id="bounds"><rect x="21" y="4" width="451" height="206"/></clipPath></defs>';
 str+='<g stroke="'+grid+'" stroke-width="1" fill="none"><path d="M21 4V210H472"/></g>';
 for(let i=1;i<=14;i++)for(let k=1;k<=6;k++){
   str+='<circle cx="'+X(i)+'" cy="'+Y(k)+'" r="1.8" fill="'+grid+'"/>';
 }
 str+='<g fill="'+soft+'" font-size="14" font-family="DM Sans, sans-serif" text-anchor="middle">';
 for(let i=0;i<=14;i+=2)str+='<text x="'+X(i)+'" y="230">'+i+'</text>';
 for(let k=2;k<=6;k+=2)str+='<text x="8" y="'+(Y(k)+5)+'">'+k+'</text>';
 str+='<text x="470" y="230">x</text><text x="8" y="13">y</text></g>';
 str+='<g clip-path="url(#bounds)" fill="none"><path d="M21 '+Y(y)+'H'+X(x)+'V210" stroke="'+gold+'" stroke-dasharray="3 4" stroke-opacity=".68"/>';
 str+='<ellipse cx="21" cy="210" rx="'+30*Math.sqrt(u/r)+'" ry="'+30*Math.sqrt(u/c)+'" stroke="'+gold+'" stroke-width="1.8"/></g>';
 el('plot').innerHTML=str;
 const text='('+x+', '+y+')';
 el('plot').setAttribute('aria-label','Level '+u+' through '+text);
 Array.from(el('dots').children).forEach((b,i)=>b.setAttribute('aria-pressed',String(i===index)));
}
function choose(i){
 index=mod(i,rows.length);
 el('inputs').selectedIndex=index;
 const {x,y,u,r,c,E,F,z,n,j}=rows[index], sign=j<0?'−1':'+1';
 const coef='('+r+'/5) = ('+c+'/5)';
 el('numbers').textContent=u+' = '+(r===1?'':r+' · ')+x+'² + '+c+' · '+y+'² = '+E+'² + 2 · '+F+'²';
 el('definition').textContent='('+n+'/'+u+')';
 el('resultSign').textContent=sign;
 el('coefficients').textContent=coef;
 el('working').textContent='Here 33 = (−5)² + 2 · 2². At ('+x+', '+y+') the form represents '+u+'. Using E = '+E+' and F = '+F+', modular division gives z = '+z+' because '+F+' · '+z+' ≡ '+E+' modulo '+u+'. Then −5 + 2z ≡ '+n+' modulo '+u+'. The defining symbol ('+n+'/'+u+') is '+sign+'. The two coefficient symbols '+coef+' give '+sign+' as well.';
 draw();
}
function changeForm(){
 const r=Number(el('forms').value);
 rows=points(r);
 el('inputs').replaceChildren();
 el('dots').replaceChildren();
 rows.forEach(({u,x,y},i)=>{
   const option=document.createElement('option');
   option.textContent='u = '+u+'\u2002 · \u2002('+x+', '+y+')'; option.value=String(i);
   el('inputs').append(option);
   const b=document.createElement('button');
   b.type='button';b.style.left=(100*X(x)/480)+'%';b.style.top=(100*Y(y)/234)+'%';
   b.setAttribute('aria-label','Input '+u+' at x '+x+', y '+y);
   b.addEventListener('click',()=>choose(i));el('dots').append(b);
 });
 choose(r===2?rows.findIndex(v=>v.u===83):0);
}
el('prev').addEventListener('click',()=>choose(index-1));
el('next').addEventListener('click',()=>choose(index+1));
el('forms').addEventListener('change',changeForm);
el('inputs').addEventListener('change',()=>choose(el('inputs').selectedIndex));
changeForm();
})();
