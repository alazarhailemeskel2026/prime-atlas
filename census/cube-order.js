/* Three orderings of an s-by-s-by-s volume. Coordinates are integers.
   For powers of two, use interleaving, Gray decoding and low-bit axis
   reflections / swaps for the n-dimensional Hilbert construction.
   For side 10, snake along rows and alternate the direction of each slab. */
function cubeOrder(id,s,layout=0){
  const k=Math.floor(id/(s*s)),r=Math.floor(id/s)%s,x=id%s;
  if(layout===1)return [x,r,k];
  if((s&(s-1))!==0||layout===2)return [(Math.floor(id/s)&1)?s-1-x:x,(k&1)?s-1-r:r,k];
  const v=[0,0,0];
  for(let bit=1,b=0;bit<s;bit*=2,b+=3){
    for(let j=0;j<3;j++)v[2-j]|=((id>>>(b+j))&1)*bit;
  }
  const high=v[2]>>>1;
  v[2]^=v[1];v[1]^=v[0];v[0]^=high;
  for(let half=2;half<s;half*=2){
    const mask=half-1;
    for(let j=2;j>=0;j--){
      if(v[j]&half)v[0]^=mask;
      else{
        const toggle=(v[0]^v[j])&mask;
        v[0]^=toggle;v[j]^=toggle;
      }
    }
  }
  return v;
}
if(typeof module==='object'&&module.exports)module.exports=cubeOrder;
