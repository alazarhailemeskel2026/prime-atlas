// Prime Atlas · point world
// A small WebGL2 renderer written for this site. It holds one set of points and
// moves each of them between arrangements ("layers") on the GPU.
// Coordinates and colors always come from the caller. Nothing here is decorative data.

export const TEX_W = 256, TEX_H = 128, CAPACITY = TEX_W * TEX_H;   // 32,768 points
const COUNTED = CAPACITY * 2;                                     // numbers held by the first half of a layer

// Where point id is right now. Shared by the points and their numerals.
const PLACE = `
uniform sampler2DArray uPos, uCol;
uniform int uA, uB;
uniform float uT, uSwirl, uStagger;
uniform vec4 uWave;              // direction of the sweep and its weight
uniform vec3 uEye; uniform vec2 uFront;                           // hide the far side of an upright solid: weight, light left on it
uniform float uSquare;           // 0 a round solid, 1 a square one
float hash(int i){ uint n=uint(i)*747796405u+2891336453u; n=((n>>((n>>28u)+4u))^n)*277803737u; n=(n>>22u)^n; return float(n)*(1./4294967295.); }
vec3 flow(vec3 p,float s){
  return vec3(sin(p.y*2.3+s*6.3)+cos(p.z*1.9-s*3.1), sin(p.z*2.1+s*5.2)+cos(p.x*2.5+s*4.4), sin(p.x*1.8-s*5.7)+cos(p.y*2.2+s*2.7));
}
void place(int id, out vec4 q, out vec4 c, out float bump){
  ivec2 uv=ivec2(id&255,id>>8); q=texelFetch(uPos,ivec3(uv,uA),0); c=texelFetch(uCol,ivec3(uv,uA),0); bump=0.;
  if(uT>0.){
    vec4 a=q, b=texelFetch(uPos,ivec3(uv,uB),0), cb=texelFetch(uCol,ivec3(uv,uB),0);
    float r=hash(id&16383), sweep=clamp(dot(a.xyz,uWave.xyz)*.5+.5,0.,1.);
    float t=clamp(uT*(1.+uStagger)-mix(r,sweep,uWave.w)*uStagger,0.,1.);
    t=t*t*t*(t*(t*6.-15.)+10.);
    bump=4.*t*(1.-t);
    q=mix(a,b,t); c=mix(c,cb,t);
    q.xyz+=flow(q.xyz*.8,r)*bump*uSwirl*(.35+.65*r);
  }
}
float facing(vec3 p){
  if(uFront.x<=0.) return 1.;
  vec3 r=normalize(vec3(p.x,0.,p.z)+vec3(1e-6)), s=abs(p.x)>abs(p.z)?vec3(sign(p.x),0.,0.):vec3(0.,0.,sign(p.z));
  float f=dot(mix(r,s,uSquare),normalize(uEye-p));
  return mix(1.,mix(uFront.y,1.,smoothstep(mix(-.04,0.,uSquare),mix(.34,.1,uSquare),f)),uFront.x);
}`;

// Points are small quads, not gl.POINTS: phones cap the size of points and drop them at the edge of the screen.
// uWall turns them into flat panes on the four sides of an upright square tower.
const POINT_VS = `#version 300 es
precision highp float; precision highp int; precision highp sampler2DArray;
${PLACE}
uniform float uPx, uScale, uFocus, uBlur, uFog, uMinPx, uMaxPx, uGain, uWall, uMarkGrow;
uniform mat4 uView, uProj;
uniform vec2 uShift, uRes, uPane;
uniform int uMark;
out vec3 vCol; out float vSoft, vPx, vAlpha; out vec2 vQ;
void main(){
  int id=gl_VertexID/6, k=gl_VertexID%6;
  vec2 g=vec2(k==1||k==2||k==4?1.:-1., k==2||k==4||k==5?1.:-1.); vQ=g;
  vec4 q,c; float bump; place(id,q,c,bump);
  if(id==uMark){ q.w=max(q.w,.004)*uMarkGrow; c=vec4(1.,1.,1.,.62); }
  vec4 v=uView*vec4(q.xyz,1.);
  float z=max(.001,-v.z);
  gl_Position=uProj*v; gl_Position.xy+=uShift*gl_Position.w;
  float size=q.w*uScale*(1.-.35*bump);
  float px=size*uPx/z;
  float coc=min(uMaxPx,abs(z-uFocus)/z*uBlur);
  float want=max(px,uMinPx);
  float full=min(uMaxPx,sqrt(want*want+coc*coc)+1.5);
  vPx=full; vSoft=clamp(coc/full,0.,1.);
  float fog=exp(-max(0.,z-uFocus)*uFog)*smoothstep(.03,.25,z);
  float energy=(px*px)/(full*full);
  vAlpha=c.a*4.*fog*uGain*facing(q.xyz)*mix(energy*min(1.,(px*px)/(want*want)+.25),1.,uWall);
  vCol=c.rgb*c.rgb;              // stored with a square-root curve
  if(c.a<.003||size<=0.||v.z>-.03){ gl_Position=vec4(2.,2.,2.,1.); return; }
  vec4 flat_=gl_Position; flat_.xy+=g*full/uRes*flat_.w;
  if(uWall>0.){
    vec3 side=abs(q.x)>abs(q.z)?vec3(0.,0.,1.):vec3(1.,0.,0.);
    vec4 w=uProj*(uView*vec4(q.xyz+side*g.x*uPane.x*(q.w>.5?1.:q.w/.01)+vec3(0.,g.y*uPane.y*(q.w>.5?1.:q.w/.01),0.),1.)); w.xy+=uShift*w.w;
    flat_=mix(flat_,w,uWall);
  }
  gl_Position=flat_;
}`;
const POINT_FS = `#version 300 es
precision highp float;
in vec3 vCol; in float vSoft, vPx, vAlpha; in vec2 vQ; uniform float uWall;
out vec4 o;
void main(){
  vec2 f=fwidth(vQ); float r2=dot(vQ,vQ);
  if(uWall<=0.&&r2>1.) discard;
  float r=sqrt(r2), aa=2.4/vPx;
  float edge=1.-smoothstep(max(0.,1.-max(aa,vSoft*.85)),1.,r);
  float h=sqrt(max(0.,1.-r2)), big=smoothstep(7.,16.,vPx)*(1.-vSoft);
  float ball=.2+.82*max(0.,dot(vec3(vQ,h),vec3(-.36,.55,.754)))+.85*pow(max(0.,dot(vec3(vQ,h),vec3(-.2,.36,.91))),44.);
  float s=edge*mix(mix(.62+.55*h,ball,big),1.,vSoft);
  if(uWall>0.){ vec2 e=1.-smoothstep(1.-f*1.1,vec2(1.),abs(vQ)); s=mix(s,e.x*e.y,uWall); }
  s*=vAlpha; o=vec4(vCol*s,s);
}`;
// The number of each point, drawn under it once it is large enough to read.
const DIGIT_VS = `#version 300 es
precision highp float; precision highp int; precision highp sampler2DArray;
${PLACE}
uniform float uPx, uEm, uFocus, uFog, uFrom, uTo, uDrop, uRow; uniform mat4 uView, uProj; uniform vec2 uShift, uRes;
out vec2 vUv; out float vA; out vec3 vC;
void main(){
  int id=gl_InstanceID, slot=gl_VertexID/6, k=gl_VertexID%6;
  int n=id>9999?5:id>999?4:id>99?3:id>9?2:1;
  gl_Position=vec4(2.,2.,2.,1.); if(slot>=n) return;
  vec4 q,c; float bump; place(id,q,c,bump); if(c.a<.003||q.w<=0.||bump>.6) return;
  if(uRow<90.){ q.y=uRow; q.w=0.; }                              // one shared line of numerals
  vec4 v=uView*vec4(q.xyz,1.); float z=-v.z; if(z<.05) return;
  float em=uEm*uPx/z; float a=smoothstep(uFrom,uTo,em)*(1.-bump*1.6)*facing(q.xyz); if(a<.01) return;
  int p=1; for(int i=0;i<n-1-slot;i++) p*=10; int d=(id/p)%10;
  vec2 g=vec2(k==1||k==2||k==4?1.:0., k==2||k==4||k==5?1.:0.);
  vec4 o=uProj*v; o.xy+=uShift*o.w;
  float x=(float(slot)-float(n)*.5+g.x)*em*.6, y=-(q.w*uPx/z*.5+em*uDrop)-(1.-g.y)*em;
  o.xy+=vec2(x,y)/(uRes*.5)*o.w; gl_Position=o;
  vUv=vec2((float(d)+g.x)/10.,1.-g.y); vA=a*exp(-max(0.,z-uFocus)*uFog*1.4)*min(1.,.35+c.a*1.6); vC=mix(vec3(.55,.68,.76),c.rgb*c.rgb*1.4,.45);
}`;
const DIGIT_FS = `#version 300 es
precision highp float; in vec2 vUv; in float vA; in vec3 vC; uniform sampler2D uGlyph; out vec4 o;
void main(){ float s=texture(uGlyph,vUv).r*vA; if(s<.004) discard; o=vec4(vC*s,s); }`;

const CARD_VS = `#version 300 es
precision highp float; precision highp int; precision highp sampler2DArray;
layout(location=0) in vec4 aAt;                                  // center and brightness
layout(location=1) in vec4 aTo;                                  // half width, half height, tile, turn about the vertical
layout(location=2) in vec2 aNear;                                // place in the sheet of sharp pictures, and how far it has faded in
uniform mat4 uView,uProj; uniform vec2 uShift; uniform vec4 uSheet,uSharp; uniform float uFocus,uFog,uAlpha,uGrow;
out vec2 vUv,vUs; out float vA,vS; out vec2 vK;
void main(){ vec2 k=vec2(float(gl_VertexID&1),float(gl_VertexID>>1)); vK=k*2.-1.;
  vec3 p=aAt.xyz+vec3(cos(aTo.w)*vK.x*aTo.x*uGrow, vK.y*aTo.y*uGrow, sin(aTo.w)*vK.x*aTo.x*uGrow);
  vec4 v=uView*vec4(p,1.); gl_Position=uProj*v; gl_Position.xy+=uShift*gl_Position.w;
  float c=mod(aTo.z,uSheet.x), r=floor(aTo.z/uSheet.x); vec2 e=.5/uSheet.zw;
  vUv=(vec2(c,r)+mix(e*uSheet.xy,1.-e*uSheet.xy,vec2(k.x,1.-k.y)))/uSheet.xy;
  vec2 h=.5/uSharp.zw; vUs=(vec2(mod(aNear.x,uSharp.x),floor(aNear.x/uSharp.x))+mix(h*uSharp.xy,1.-h*uSharp.xy,vec2(k.x,1.-k.y)))/uSharp.xy; vS=aNear.y;
  vA=aAt.w*uAlpha*exp(-max(0.,-v.z-uFocus)*uFog)*smoothstep(.3,.95,-v.z); }`;
const CARD_FS = `#version 300 es
precision highp float; in vec2 vUv,vUs,vK; in float vA,vS; uniform sampler2D uImage,uNear; out vec4 o;
void main(){ vec3 t=texture(uImage,vUv).rgb; if(vS>0.) t=mix(t,clamp(texture(uNear,vUs).rgb*vec3(1.042,1.08,1.133)-vec3(.042,.08,.133),0.,1.),vS); vec3 c=pow(t,vec3(1.8)); float e=smoothstep(1.,.94,max(abs(vK.x),abs(vK.y))); o=vec4(c*vA*e*1.9,vA*e); }`;
const LINE_VS = `#version 300 es
precision highp float;
layout(location=0) in vec3 aA; layout(location=1) in vec3 aB;
layout(location=2) in vec4 aC; layout(location=3) in vec4 aD;   // D: width, phase, dash, how much the A end fades
uniform mat4 uView,uProj; uniform vec2 uShift,uRes; uniform float uAlpha,uDraw,uStep,uFocus,uFog,uWidth,uThin;
out vec4 vCol; out float vSide,vW,vAlong,vDash;
void main(){
  vec2 k=vec2(float(gl_VertexID&1),float(gl_VertexID>>1));
  float grow=uStep>0.?clamp((uDraw-aD.y)/uStep+1.,0.,1.):clamp(uDraw*1.6-aD.y*.6,0.,1.); grow=grow*grow*(3.-2.*grow);   // one row after another, or all of them overlapping
  vec3 B=mix(aA,aB,grow);
  vec4 va=uView*vec4(aA,1.), vb=uView*vec4(B,1.);
  float near=-.05; if(va.z>near&&vb.z>near){gl_Position=vec4(2.);return;}
  if(va.z>near) va=mix(vb,va,(near-vb.z)/(va.z-vb.z));
  if(vb.z>near) vb=mix(va,vb,(near-va.z)/(vb.z-va.z));
  vec4 a=uProj*va,b=uProj*vb; a.xy+=uShift*a.w; b.xy+=uShift*b.w;
  vec2 sa=a.xy/a.w*uRes*.5, sb=b.xy/b.w*uRes*.5, d=sb-sa;
  float len=length(d); d=len>.0001?d/len:vec2(1.,0.);
  float w=aD.x*uWidth*.5+1.2;
  vec4 c=mix(a,b,k.x);
  vec2 off=vec2(-d.y,d.x)*(k.y*2.-1.)*w;
  c.xy+=off/(uRes*.5)*c.w;
  gl_Position=c; vSide=(k.y*2.-1.)*w; vW=aD.x*uWidth*.5; vAlong=k.x*len; vDash=aD.z;
  float z=-mix(va.z,vb.z,k.x);
  float far=uThin>0.?min(1.,uThin*uThin/(z*z)):1.;                // parallel lines crowd together with distance, so each one gives less light
  vCol=vec4(aC.rgb*aC.rgb,aC.a*uAlpha*far*(1.-aD.w*(1.-k.x))*exp(-max(0.,z-uFocus)*uFog)*step(.0001,grow));
}`;

const LINE_FS = `#version 300 es
precision highp float; in vec4 vCol; in float vSide,vW,vAlong,vDash; out vec4 o;
void main(){
  float e=1.-smoothstep(vW-.6,vW+.8,abs(vSide));
  if(vDash>0.) e*=smoothstep(.0,.14,abs(fract(vAlong/vDash)-.5)-.18);
  float s=e*vCol.a; if(s<.0008) discard; o=vec4(vCol.rgb*s,s);
}`;

const PLANE_VS = `#version 300 es
precision highp float; uniform mat4 uView,uProj; uniform vec2 uShift;
uniform vec3 uO,uU,uV; out vec2 vP;
void main(){ vec2 k=vec2(float(gl_VertexID&1),float(gl_VertexID>>1))*2.-1.; vP=k;
  gl_Position=uProj*uView*vec4(uO+uU*k.x+uV*k.y,1.); gl_Position.xy+=uShift*gl_Position.w; }`;

const PLANE_FS = `#version 300 es
precision highp float; in vec2 vP; uniform vec4 uColor; uniform float uRound,uGrid; out vec4 o;
float line(float x){ float w=fwidth(x); return 1.-smoothstep(0.,w*1.4,abs(fract(x-.5)-.5)); }
void main(){
  float r=uRound>.5?length(vP):max(abs(vP.x),abs(vP.y));
  float w=fwidth(r), inside=1.-smoothstep(1.-w*1.5,1.,r);
  float rim=smoothstep(1.-w*4.,1.-w*1.5,r)*inside;
  float g=uGrid>0.?max(line(vP.x*uGrid),line(vP.y*uGrid))*.35:0.;
  float s=(.16+.12*smoothstep(.2,1.,r)+g*.5)*inside+rim*1.1; s*=uColor.a;
  o=vec4(uColor.rgb*uColor.rgb*s,s);
}`;

const QUAD_VS = `#version 300 es
precision highp float; out vec2 vUv;
void main(){ vec2 k=vec2(float((gl_VertexID<<1)&2),float(gl_VertexID&2)); vUv=k; gl_Position=vec4(k*2.-1.,0.,1.); }`;

const DOWN_FS = `#version 300 es
precision highp float; in vec2 vUv; uniform sampler2D uTex; uniform vec2 uTexel; uniform float uFirst; out vec4 o;
vec3 s(vec2 d){ return min(texture(uTex,vUv+d*uTexel).rgb,vec3(60.)); }
float k(vec3 c){ return 1./(1.+max(c.r,max(c.g,c.b))); }
void main(){
  vec3 a=s(vec2(-2,-2)),b=s(vec2(0,-2)),c=s(vec2(2,-2)),d=s(vec2(-2,0)),e=s(vec2(0)),f=s(vec2(2,0)),g=s(vec2(-2,2)),h=s(vec2(0,2)),i=s(vec2(2,2));
  vec3 j=s(vec2(-1,-1)),l=s(vec2(1,-1)),m=s(vec2(-1,1)),n=s(vec2(1,1));
  if(uFirst>.5){
    vec3 q0=(j+l+m+n)*.25,q1=(a+b+d+e)*.25,q2=(b+c+e+f)*.25,q3=(d+e+g+h)*.25,q4=(e+f+h+i)*.25;
    float w0=k(q0)*.5,w1=k(q1)*.125,w2=k(q2)*.125,w3=k(q3)*.125,w4=k(q4)*.125;
    o=vec4((q0*w0+q1*w1+q2*w2+q3*w3+q4*w4)/(w0+w1+w2+w3+w4),1.);
  } else o=vec4(e*.125+(a+c+g+i)*.03125+(b+d+f+h)*.0625+(j+l+m+n)*.125,1.);
}`;

const UP_FS = `#version 300 es
precision highp float; in vec2 vUv; uniform sampler2D uTex; uniform vec2 uTexel; uniform float uMix; out vec4 o;
void main(){ vec2 t=uTexel; vec3 c=texture(uTex,vUv).rgb*4.;
  c+=(texture(uTex,vUv+vec2(t.x,0)).rgb+texture(uTex,vUv-vec2(t.x,0)).rgb+texture(uTex,vUv+vec2(0,t.y)).rgb+texture(uTex,vUv-vec2(0,t.y)).rgb)*2.;
  c+=texture(uTex,vUv+t).rgb+texture(uTex,vUv-t).rgb+texture(uTex,vUv+vec2(t.x,-t.y)).rgb+texture(uTex,vUv+vec2(-t.x,t.y)).rgb;
  o=vec4(c/16.*uMix,1.); }`;

const FINAL_FS = `#version 300 es
precision highp float; in vec2 vUv; out vec4 o;
uniform sampler2D uScene,uGlow; uniform float uGlowAmt,uExposure,uSeed; uniform vec4 uShade; uniform vec2 uRes; uniform vec3 uBase;
float hash(vec2 p){ vec3 q=fract(vec3(p.xyx)*.1031); q+=dot(q,q.yzx+33.33); return fract((q.x+q.y)*q.z); }
void main(){
  vec3 c=texture(uScene,vUv).rgb+texture(uGlow,vUv).rgb*uGlowAmt;
  vec2 p=vUv*2.-1.;
  // Keep the reading side quiet. xy points toward the text, z is strength, w is reach.
  float side=dot(p,uShade.xy); float quiet=smoothstep(uShade.w-.75,uShade.w+.35,side)*uShade.z;
  c*=1.-quiet;
  c*=1.-.32*smoothstep(.75,1.75,length(p*vec2(.92,1.)));
  c=uBase+c*uExposure;
  float m=max(c.r,max(c.g,c.b)); float k=m>.0001?(1.-exp(-m))/m:1.;
  vec3 t=c*k; t=mix(t,vec3(max(t.r,max(t.g,t.b))),smoothstep(1.4,7.,m)*.55);
  t=pow(max(t,0.),vec3(1./2.2));
  t+=(hash(gl_FragCoord.xy+uSeed)-.5)/255.*1.6;
  o=vec4(t,1.);
}`;

const id4 = () => new Float32Array([1,0,0,0, 0,1,0,0, 0,0,1,0, 0,0,0,1]);
export const lerp = (a, b, t) => a + (b - a) * t;
export const clamp = (x, a, b) => x < a ? a : x > b ? b : x;
export const smooth = t => { t = clamp(t, 0, 1); return t * t * (3 - 2 * t); };
export const smoother = t => { t = clamp(t, 0, 1); return t * t * t * (t * (t * 6 - 15) + 10); };

let able = null;                                                                // asked once, because browsers allow only a few graphics contexts
export function supported() {
  if (able === null) try { const gl = document.createElement('canvas').getContext('webgl2'); able = !!gl; gl?.getExtension('WEBGL_lose_context')?.loseContext(); } catch { able = false; }
  return able;
}

export class World {
  constructor(canvas, {layers = 16, count = CAPACITY, onLost, onRestored} = {}) {
    this.canvas = canvas; this.nLayers = layers; this.count = count;
    this.layers = Array.from({length: layers}, () => null);
    this.lines = new Map(); this.planes = new Map();
    this.view = id4(); this.proj = id4(); this.shift = [0, 0];
    this.width = this.height = 1; this.dpr = 1; this.quality = 1;
    this.budget = matchMedia('(pointer: coarse)').matches ? 2.6e6 : 5.2e6;
    this.lost = false;
    canvas.addEventListener('webglcontextlost', e => { e.preventDefault(); this.lost = true; onLost?.(); });
    canvas.addEventListener('webglcontextrestored', () => { this.lost = false; this.#init(); this.#reload(); onRestored?.(); });
    this.#init();
  }

  #program(vs, fs) {
    const gl = this.gl, p = gl.createProgram();
    for (const [type, src] of [[gl.VERTEX_SHADER, vs], [gl.FRAGMENT_SHADER, fs]]) {
      const s = gl.createShader(type); gl.shaderSource(s, src); gl.compileShader(s);
      if (!gl.getShaderParameter(s, gl.COMPILE_STATUS) && !gl.isContextLost()) throw Error(gl.getShaderInfoLog(s));
      gl.attachShader(p, s);
    }
    gl.linkProgram(p);
    if (!gl.getProgramParameter(p, gl.LINK_STATUS) && !gl.isContextLost()) throw Error(gl.getProgramInfoLog(p));
    const u = {}, n = gl.getProgramParameter(p, gl.ACTIVE_UNIFORMS);
    for (let i = 0; i < n; i++) { const a = gl.getActiveUniform(p, i); u[a.name] = gl.getUniformLocation(p, a.name); }
    return {p, u};
  }

  #init() {
    const gl = this.gl = this.gl ?? this.canvas.getContext('webgl2', {alpha: false, antialias: false, depth: false, stencil: false, powerPreference: 'high-performance'});
    if (!gl) throw Error('WebGL2 is not available.');
    this.hdr = !!(gl.getExtension('EXT_color_buffer_float') || gl.getExtension('EXT_color_buffer_half_float'));
    this.progs = {
      point: this.#program(POINT_VS, POINT_FS), line: this.#program(LINE_VS, LINE_FS), plane: this.#program(PLANE_VS, PLANE_FS),
      digit: this.#program(DIGIT_VS, DIGIT_FS), card: this.#program(CARD_VS, CARD_FS),
      down: this.#program(QUAD_VS, DOWN_FS), up: this.#program(QUAD_VS, UP_FS), final: this.#program(QUAD_VS, FINAL_FS)
    };
    this.empty = gl.createVertexArray();
    const tex = (format) => {
      const t = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D_ARRAY, t);
      gl.texStorage3D(gl.TEXTURE_2D_ARRAY, 1, format, TEX_W, TEX_H, this.nLayers);
      for (const k of [gl.TEXTURE_MIN_FILTER, gl.TEXTURE_MAG_FILTER]) gl.texParameteri(gl.TEXTURE_2D_ARRAY, k, gl.NEAREST);
      for (const k of [gl.TEXTURE_WRAP_S, gl.TEXTURE_WRAP_T]) gl.texParameteri(gl.TEXTURE_2D_ARRAY, k, gl.CLAMP_TO_EDGE);
      return t;
    };
    this.posTex = tex(gl.RGBA32F); this.colTex = tex(gl.RGBA8);
    this.targets = null; this.glyphs = null;
    gl.disable(gl.DEPTH_TEST); gl.disable(gl.CULL_FACE);
  }

  #reload() {
    this.layers.forEach((l, i) => l && this.upload(i));
    for (const [name, g] of this.lines) this.setLines(name, g.data);
    if (this.numeralFont) this.numerals(this.numeralFont);
    if (this.cards) this.setCards(this.cards.data);
    if (this.sharp) { const {columns, rows, width, height} = this.sharp; this.sharpSheet(columns, rows, width, height); }
    this.resize(true);
  }

  // Layers. pos holds x, y, z and size. col holds r, g, b (square-root curve) and brightness / 4.
  layer(i, pos, col) {
    const n = CAPACITY * 4;
    const P = new Float32Array(n), C = new Uint8Array(n);
    P.set(pos.subarray(0, n)); C.set(col.subarray(0, n));
    this.layers[i] = {pos: P, col: C, tween: null};
    this.upload(i);
    return this.layers[i];
  }
  // The same without a copy: the caller keeps writing into its own arrays and calls upload.
  adopt(i, cloud) { this.layers[i] = {pos: cloud.pos, col: cloud.col, tween: null}; this.upload(i); return this.layers[i]; }
  // what: 1 positions, 2 colors, 3 both. rows: 64 sends only the first 16,384 points.
  upload(i, what = 3, rows = TEX_H) {
    const gl = this.gl, l = this.layers[i];
    if (this.lost || !l) return;
    gl.activeTexture(gl.TEXTURE0);
    if (what & 1) { gl.bindTexture(gl.TEXTURE_2D_ARRAY, this.posTex); gl.texSubImage3D(gl.TEXTURE_2D_ARRAY, 0, 0, 0, i, TEX_W, rows, 1, gl.RGBA, gl.FLOAT, l.pos); }
    if (what & 2) { gl.bindTexture(gl.TEXTURE_2D_ARRAY, this.colTex); gl.texSubImage3D(gl.TEXTURE_2D_ARRAY, 0, 0, 0, i, TEX_W, rows, 1, gl.RGBA, gl.UNSIGNED_BYTE, l.col); }
  }
  // Numerals 0 to 9 in one strip, drawn with the site's own font.
  numerals(font = '500 84px "DM Sans", system-ui, sans-serif') {
    const c = document.createElement('canvas'), w = 64, h = 104; c.width = w * 10; c.height = h; this.numeralFont = font;
    const g = c.getContext('2d'); g.fillStyle = '#000'; g.fillRect(0, 0, c.width, h); g.fillStyle = '#fff'; g.font = font; g.textAlign = 'center'; g.textBaseline = 'alphabetic';
    for (let d = 0; d < 10; d++) g.fillText(d, w * (d + .5), 82);
    this.glyphs = this.#image(c, true);
    return this.glyphs;
  }
  #image(source, mips) {
    const gl = this.gl, t = gl.createTexture(); if (this.lost) return t;
    gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, t);
    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA8, gl.RGBA, gl.UNSIGNED_BYTE, source);
    if (mips) gl.generateMipmap(gl.TEXTURE_2D);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, mips ? gl.LINEAR_MIPMAP_LINEAR : gl.LINEAR); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.LINEAR);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
    return t;
  }
  // Picture cards from one sheet. Eight numbers per card: x, y, z, brightness, half width, half height, tile, turn.
  setCards(data, sheet) {
    const gl = this.gl; let c = this.cards;
    if (sheet) this.sheet = sheet;                                 // {image, columns, rows, width, height}
    if (!c || c.gl !== this.posTex) c = this.cards = {gl: this.posTex, vao: gl.createVertexArray(), buf: gl.createBuffer(), tex: null};
    c.data = data; c.n = data.length / 8; if (this.lost) return;
    if (!c.tex || sheet) { gl.deleteTexture(c.tex); c.tex = this.#image(this.sheet.image, true); }
    gl.bindVertexArray(c.vao); gl.bindBuffer(gl.ARRAY_BUFFER, c.buf); gl.bufferData(gl.ARRAY_BUFFER, data, gl.DYNAMIC_DRAW);
    for (const [loc, off] of [[0, 0], [1, 16]]) { gl.enableVertexAttribArray(loc); gl.vertexAttribPointer(loc, 4, gl.FLOAT, false, 32, off); gl.vertexAttribDivisor(loc, 1); }
    gl.bindVertexArray(null);
  }
  // Sharp pictures for the cards close by. put() fills one place, setSharp() says which card uses which place.
  sharpSheet(columns, rows, width, height) {
    const gl = this.gl, t = gl.createTexture(); this.sharp = {columns, rows, width, height, tex: t, of: this.posTex}; if (this.lost) return;
    gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, t); gl.texStorage2D(gl.TEXTURE_2D, 1, gl.RGBA8, columns * width, rows * height);
    for (const [k, v] of [[gl.TEXTURE_MIN_FILTER, gl.LINEAR], [gl.TEXTURE_MAG_FILTER, gl.LINEAR], [gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE]]) gl.texParameteri(gl.TEXTURE_2D, k, v);
  }
  put(place, picture) {
    const gl = this.gl, s = this.sharp; if (this.lost || !s) return; gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, s.tex);
    gl.texSubImage2D(gl.TEXTURE_2D, 0, place % s.columns * s.width, Math.floor(place / s.columns) * s.height, gl.RGBA, gl.UNSIGNED_BYTE, picture);
  }
  setSharp(data) {                                                 // two numbers per card
    const gl = this.gl, c = this.cards; if (this.lost || !c) return; c.near ??= gl.createBuffer();
    gl.bindVertexArray(c.vao); gl.bindBuffer(gl.ARRAY_BUFFER, c.near); gl.bufferData(gl.ARRAY_BUFFER, data, gl.DYNAMIC_DRAW);
    gl.enableVertexAttribArray(2); gl.vertexAttribPointer(2, 2, gl.FLOAT, false, 8, 0); gl.vertexAttribDivisor(2, 1); gl.bindVertexArray(null);
  }
  // Move one layer to new coordinates or colors over time.
  tween(i, {pos, col}, ms = 700, now = performance.now()) {
    const l = this.layers[i]; if (!l) return;
    if (ms <= 0) { if (pos) l.pos.set(pos); if (col) l.col.set(col); l.tween = null; this.upload(i, (pos ? 1 : 0) | (col ? 2 : 0)); return; }
    l.tween = {p0: pos && l.pos.slice(), p1: pos, c0: col && l.col.slice(), c1: col, start: now, ms};
  }
  step(now) {
    let busy = false;
    this.layers.forEach((l, i) => {
      const w = l?.tween; if (!w) return;
      const t = clamp((now - w.start) / w.ms, 0, 1), e = smoother(t);
      if (w.p1) for (let k = 0, n = w.p1.length; k < n; k++) l.pos[k] = w.p0[k] + (w.p1[k] - w.p0[k]) * e;
      if (w.c1) for (let k = 0, n = w.c1.length; k < n; k++) l.col[k] = w.c0[k] + (w.c1[k] - w.c0[k]) * e;
      this.upload(i, (w.p1 ? 1 : 0) | (w.c1 ? 2 : 0), Math.max(w.p1?.length ?? 0, w.c1?.length ?? 0) > COUNTED ? TEX_H : TEX_H / 2);
      if (t >= 1) l.tween = null; else busy = true;
    });
    return busy;
  }

  // Lines. Fourteen numbers per segment: a.xyz, b.xyz, r, g, b, a, width, phase, dash, spare.
  setLines(name, data) {
    const gl = this.gl; let g = this.lines.get(name);
    if (!g || g.gl !== this.posTex) { g = {vao: gl.createVertexArray(), buf: gl.createBuffer(), gl: this.posTex}; this.lines.set(name, g); }
    g.data = data; g.n = data.length / 14;
    if (this.lost) return;
    gl.bindVertexArray(g.vao); gl.bindBuffer(gl.ARRAY_BUFFER, g.buf); gl.bufferData(gl.ARRAY_BUFFER, data, gl.DYNAMIC_DRAW);
    [[0, 3, 0], [1, 3, 12], [2, 4, 24], [3, 4, 40]].forEach(([loc, n, off]) => {
      gl.enableVertexAttribArray(loc); gl.vertexAttribPointer(loc, n, gl.FLOAT, false, 56, off); gl.vertexAttribDivisor(loc, 1);
    });
    gl.bindVertexArray(null);
  }

  resize(force) {
    const box = this.canvas.getBoundingClientRect();
    const w = Math.max(1, box.width), h = Math.max(1, box.height);
    const cap = Math.min(window.devicePixelRatio || 1, 2);
    const limit = Math.sqrt(this.budget / (w * h));                 // a ceiling on shaded pixels, whatever the screen
    const dpr = Math.min(cap, limit) * this.quality;
    const W = Math.max(2, Math.round(w * dpr)), H = Math.max(2, Math.round(h * dpr));
    this.width = w; this.height = h;
    if (!force && this.canvas.width === W && this.canvas.height === H && this.targets) return false;
    this.dpr = W / w; this.canvas.width = W; this.canvas.height = H;
    if (this.lost) return true;
    const gl = this.gl;
    if (this.targets) for (const t of this.targets) { gl.deleteTexture(t.tex); gl.deleteFramebuffer(t.fb); }
    const make = (w, h) => {
      const tex = gl.createTexture(), fb = gl.createFramebuffer();
      gl.bindTexture(gl.TEXTURE_2D, tex);
      if (this.hdr) gl.texStorage2D(gl.TEXTURE_2D, 1, gl.RGBA16F, w, h); else gl.texStorage2D(gl.TEXTURE_2D, 1, gl.RGBA8, w, h);
      for (const k of [gl.TEXTURE_MIN_FILTER, gl.TEXTURE_MAG_FILTER]) gl.texParameteri(gl.TEXTURE_2D, k, gl.LINEAR);
      for (const k of [gl.TEXTURE_WRAP_S, gl.TEXTURE_WRAP_T]) gl.texParameteri(gl.TEXTURE_2D, k, gl.CLAMP_TO_EDGE);
      gl.bindFramebuffer(gl.FRAMEBUFFER, fb); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, tex, 0);
      return {tex, fb, w, h};
    };
    this.targets = [make(W, H)];
    let a = W, b = H;
    for (let i = 0; i < 6; i++) { a = Math.max(2, a >> 1); b = Math.max(2, b >> 1); this.targets.push(make(a, b)); if (Math.min(a, b) < 12) break; }
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    return true;
  }

  // Camera. yaw and pitch in radians, target in world units.
  camera({yaw = 0, pitch = 0, roll = 0, dist = 4, fov = .62, tx = 0, ty = 0, tz = 0, sx = 0, sy = 0}) {
    const cy = Math.cos(yaw), sy1 = Math.sin(yaw), cp = Math.cos(pitch), sp = Math.sin(pitch), cr = Math.cos(roll), sr = Math.sin(roll);
    // Rows of the rotation. The camera sits above the horizon for positive pitch.
    const r = [cy, 0, -sy1], u = [-sp * sy1, cp, -sp * cy], f = [cp * sy1, sp, cp * cy];
    const R = r.map((c, i) => c * cr + u[i] * sr), U = u.map((c, i) => c * cr - r[i] * sr);
    const v = this.view;
    v[0] = R[0]; v[4] = R[1]; v[8] = R[2]; v[12] = -(R[0] * tx + R[1] * ty + R[2] * tz);
    v[1] = U[0]; v[5] = U[1]; v[9] = U[2]; v[13] = -(U[0] * tx + U[1] * ty + U[2] * tz);
    v[2] = f[0]; v[6] = f[1]; v[10] = f[2]; v[14] = -(f[0] * tx + f[1] * ty + f[2] * tz) - dist;
    v[3] = v[7] = v[11] = 0; v[15] = 1;
    const k = 1 / Math.tan(fov / 2), asp = this.width / this.height, n = .02, F = 600, p = this.proj;
    p.fill(0); p[0] = k / asp; p[5] = k; p[10] = (F + n) / (n - F); p[11] = -1; p[14] = 2 * F * n / (n - F);
    this.shift = [sx, sy]; this.k = k; this.dist = dist; this.eye = [tx + f[0] * dist, ty + f[1] * dist, tz + f[2] * dist];
  }
  project(x, y, z) {
    const v = this.view, p = this.proj;
    const X = v[0] * x + v[4] * y + v[8] * z + v[12], Y = v[1] * x + v[5] * y + v[9] * z + v[13], Z = v[2] * x + v[6] * y + v[10] * z + v[14];
    const w = -Z; if (w <= .02) return null;
    return {x: ((p[0] * X / w + this.shift[0]) * .5 + .5) * this.width, y: (.5 - (p[5] * Y / w + this.shift[1]) * .5) * this.height, z: w};
  }
  // Nearest visible point to a position on screen. reach is in CSS pixels.
  pick(i, mx, my, reach = 14, limit = this.count) {
    const l = this.layers[i]; if (!l) return -1;
    const v = this.view, p = this.proj, P = l.pos, C = l.col, W = this.width / 2, H = this.height / 2;
    const [weight, left] = this.front ?? [0, 1], hide = weight > .5 && left < .5, sq = this.square ?? 0, E = this.eye, lo = lerp(-.04, 0, sq), least = lo + .25 * (lerp(.34, .1, sq) - lo);
    // The far side of an upright solid is not drawn, see facing() above, so nothing there can be picked.
    const away = (x, y, z) => { const r = Math.hypot(x, z) || 1, side = Math.abs(x) > Math.abs(z), nx = lerp(x / r, side ? Math.sign(x) : 0, sq), nz = lerp(z / r, side ? 0 : Math.sign(z), sq), a = E[0] - x, b = E[1] - y, c = E[2] - z; return (nx * a + nz * c) / Math.hypot(a, b, c) < least; };
    let best = 1e9, id = -1;
    for (let k = 0; k < limit; k++) {
      const o = k * 4; if (C[o + 3] < 3 || P[o + 3] <= 0) continue;
      const x = P[o], y = P[o + 1], z = P[o + 2];
      const w = -(v[2] * x + v[6] * y + v[10] * z + v[14]); if (w < .05) continue;
      const X = ((p[0] * (v[0] * x + v[4] * y + v[8] * z + v[12])) / w + this.shift[0] + 1) * W - mx;
      const Y = (1 - (p[5] * (v[1] * x + v[5] * y + v[9] * z + v[13])) / w - this.shift[1]) * H - my;
      const d = X * X + Y * Y; if (d > reach * reach || hide && away(x, y, z)) continue;
      const s = d + (w - this.dist) * 26;                          // prefer points nearer the viewer
      if (s < best) { best = s; id = k; }
    }
    return id;
  }

  // The card under a position on screen, or -1. The line of sight is cut with the plane of each card.
  // Where a card comes close to the eye it is transparent (see CARD_VS), so it is passed over there.
  pickCard(mx, my, grow = 1) {
    const c = this.cards; if (!c) return -1; const D = c.data, m = this.view, q = this.proj; let best = 1e9, id = -1;
    const dx = (mx / this.width * 2 - 1 - this.shift[0]) / q[0], dy = (1 - my / this.height * 2 - this.shift[1]) / q[5];      // direction of sight in front of the eye, (dx, dy, -1)
    for (let i = 0; i < c.n; i++) {
      const o = i * 8; if (D[o + 3] < .05) continue; const x = D[o], y = D[o + 1], z = D[o + 2], a = Math.cos(D[o + 7]), b = Math.sin(D[o + 7]);
      const cx = m[0] * x + m[4] * y + m[8] * z + m[12], cy = m[1] * x + m[5] * y + m[9] * z + m[13], cz = m[2] * x + m[6] * y + m[10] * z + m[14];
      const ux = m[0] * a + m[8] * b, uy = m[1] * a + m[9] * b, uz = m[2] * a + m[10] * b, vx = m[4], vy = m[5], vz = m[6];    // its two edges
      const nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx, down = nx * dx + ny * dy - nz; if (Math.abs(down) < 1e-6) continue;
      const t = (nx * cx + ny * cy + nz * cz) / down; if (t < .62 || t >= best) continue; const px = t * dx - cx, py = t * dy - cy, pz = -t - cz;
      if (Math.abs(px * ux + py * uy + pz * uz) <= D[o + 4] * grow && Math.abs(px * vx + py * vy + pz * vz) <= D[o + 5] * grow) { best = t; id = i; }
    }
    return id;
  }

  draw(s) {
    if (this.lost || !this.targets) return;
    const gl = this.gl, [scene, ...glow] = this.targets, {point, line, plane, down, up, final} = this.progs;
    const W = scene.w, H = scene.h, px = H * .5 * this.k;
    gl.bindFramebuffer(gl.FRAMEBUFFER, scene.fb); gl.viewport(0, 0, W, H);
    gl.clearColor(0, 0, 0, 0); gl.clear(gl.COLOR_BUFFER_BIT);
    gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE);
    const focus = s.focus ?? this.dist, fog = s.fog ?? .35;
    for (const q of s.planes ?? []) {
      if (q.alpha <= .002) continue;
      gl.useProgram(plane.p); gl.bindVertexArray(this.empty);
      gl.uniformMatrix4fv(plane.u.uView, false, this.view); gl.uniformMatrix4fv(plane.u.uProj, false, this.proj); gl.uniform2fv(plane.u.uShift, this.shift);
      gl.uniform3fv(plane.u.uO, q.o); gl.uniform3fv(plane.u.uU, q.u); gl.uniform3fv(plane.u.uV, q.v);
      gl.uniform4f(plane.u.uColor, q.color[0], q.color[1], q.color[2], q.alpha); gl.uniform1f(plane.u.uRound, q.round ? 1 : 0); gl.uniform1f(plane.u.uGrid, q.grid ?? 0);
      gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
    }
    for (const q of s.lines ?? []) {
      const g = this.lines.get(q.name); if (!g || !g.n || q.alpha <= .002) continue;
      gl.useProgram(line.p); gl.bindVertexArray(g.vao);
      gl.uniformMatrix4fv(line.u.uView, false, this.view); gl.uniformMatrix4fv(line.u.uProj, false, this.proj); gl.uniform2fv(line.u.uShift, this.shift);
      gl.uniform2f(line.u.uRes, W, H); gl.uniform1f(line.u.uAlpha, q.alpha); gl.uniform1f(line.u.uDraw, q.draw ?? 1); gl.uniform1f(line.u.uStep, q.step ?? 0);
      gl.uniform1f(line.u.uFocus, focus); gl.uniform1f(line.u.uFog, fog); gl.uniform1f(line.u.uWidth, this.dpr * (q.width ?? 1)); gl.uniform1f(line.u.uThin, q.thin ?? 0);
      gl.drawArraysInstanced(gl.TRIANGLE_STRIP, 0, 4, g.n);
    }
    if (s.cards > .002 && this.cards?.tex) {
      const {card} = this.progs, c = this.cards, q = this.sheet;
      gl.useProgram(card.p); gl.bindVertexArray(c.vao); gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, c.tex); gl.uniform1i(card.u.uImage, 0);
      gl.uniformMatrix4fv(card.u.uView, false, this.view); gl.uniformMatrix4fv(card.u.uProj, false, this.proj); gl.uniform2fv(card.u.uShift, this.shift);
      gl.uniform4f(card.u.uSheet, q.columns, q.rows, q.width, q.height); gl.uniform1f(card.u.uFocus, focus); gl.uniform1f(card.u.uFog, fog);
      gl.uniform1f(card.u.uAlpha, s.cards); gl.uniform1f(card.u.uGrow, s.grow ?? 1);
      const z = this.sharp; gl.uniform1i(card.u.uNear, 1); gl.uniform4f(card.u.uSharp, z?.columns ?? 1, z?.rows ?? 1, (z?.columns ?? 1) * (z?.width ?? 1), (z?.rows ?? 1) * (z?.height ?? 1));
      gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, z?.tex ?? c.tex); gl.activeTexture(gl.TEXTURE0); if (!c.near) gl.vertexAttrib2f(2, 0, 0);
      gl.drawArraysInstanced(gl.TRIANGLE_STRIP, 0, 4, c.n);
    }
    this.front = s.front; this.square = s.square;                                                  // for pick()
    const place = u => {
      gl.uniform1i(u.uPos, 0); gl.uniform1i(u.uCol, 1); gl.uniform1i(u.uA, s.a); gl.uniform1i(u.uB, s.b ?? s.a); gl.uniform1f(u.uT, s.t ?? 0);
      gl.uniform1f(u.uSwirl, s.swirl ?? .16); gl.uniform1f(u.uStagger, s.stagger ?? .8); gl.uniform4fv(u.uWave, s.wave ?? [0, 0, 0, 0]);
      gl.uniformMatrix4fv(u.uView, false, this.view); gl.uniformMatrix4fv(u.uProj, false, this.proj); gl.uniform2fv(u.uShift, this.shift);
      gl.uniform1f(u.uPx, px); gl.uniform1f(u.uFocus, focus); gl.uniform1f(u.uFog, fog);
      gl.uniform3fv(u.uEye, this.eye); gl.uniform2fv(u.uFront, s.front ?? [0, 1]); gl.uniform1f(u.uSquare, s.square ?? 0);
    };
    gl.bindVertexArray(this.empty);
    gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D_ARRAY, this.colTex);
    gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D_ARRAY, this.posTex);
    gl.useProgram(point.p); const u = point.u; place(u);
    gl.uniform1f(u.uScale, s.scale ?? 1); gl.uniform1f(u.uBlur, (s.blur ?? 0) * this.dpr); gl.uniform1f(u.uGain, s.gain ?? 1);
    gl.uniform1f(u.uMinPx, 1.15 * Math.max(1, this.dpr * .9)); gl.uniform1f(u.uMaxPx, 110 * this.dpr); gl.uniform2f(u.uRes, W, H);
    gl.uniform1f(u.uWall, s.wall ?? 0); gl.uniform2fv(u.uPane, s.pane ?? [.01, .01]); gl.uniform1i(u.uMark, s.mark ?? -1); gl.uniform1f(u.uMarkGrow, s.markGrow ?? 2.4);
    gl.drawArrays(gl.TRIANGLES, 0, 6 * (s.count ?? this.count));
    // Numerals, only when the camera is close enough for some of them to be legible.
    if (s.digits && this.glyphs) {
      const {digit} = this.progs, d = digit.u; gl.useProgram(digit.p); place(d);
      gl.activeTexture(gl.TEXTURE2); gl.bindTexture(gl.TEXTURE_2D, this.glyphs); gl.uniform1i(d.uGlyph, 2); gl.activeTexture(gl.TEXTURE0);
      gl.uniform1f(d.uEm, s.digits); gl.uniform1f(d.uFrom, 6.5 * this.dpr); gl.uniform1f(d.uTo, 9.5 * this.dpr); gl.uniform1f(d.uDrop, .12); gl.uniform1f(d.uRow, s.digitRow ?? 99); gl.uniform2f(d.uRes, W, H);
      gl.drawArraysInstanced(gl.TRIANGLES, 0, 30, 16384);
    }

    // Glow. Thirteen-tap reduction, then tent filters on the way back up.
    gl.disable(gl.BLEND); gl.activeTexture(gl.TEXTURE0);
    gl.useProgram(down.p); gl.uniform1i(down.u.uTex, 0);
    let src = scene;
    glow.forEach((t, i) => {
      gl.bindFramebuffer(gl.FRAMEBUFFER, t.fb); gl.viewport(0, 0, t.w, t.h); gl.bindTexture(gl.TEXTURE_2D, src.tex);
      gl.uniform2f(down.u.uTexel, 1 / src.w, 1 / src.h); gl.uniform1f(down.u.uFirst, i ? 0 : 1); gl.drawArrays(gl.TRIANGLES, 0, 3); src = t;
    });
    gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE); gl.useProgram(up.p); gl.uniform1i(up.u.uTex, 0);
    for (let i = glow.length - 1; i > 0; i--) {
      const from = glow[i], to = glow[i - 1];
      gl.bindFramebuffer(gl.FRAMEBUFFER, to.fb); gl.viewport(0, 0, to.w, to.h); gl.bindTexture(gl.TEXTURE_2D, from.tex);
      gl.uniform2f(up.u.uTexel, 1 / from.w, 1 / from.h); gl.uniform1f(up.u.uMix, s.spread ?? .82); gl.drawArrays(gl.TRIANGLES, 0, 3);
    }
    gl.disable(gl.BLEND); gl.bindFramebuffer(gl.FRAMEBUFFER, null); gl.viewport(0, 0, W, H);
    gl.useProgram(final.p); gl.uniform1i(final.u.uScene, 0); gl.uniform1i(final.u.uGlow, 1);
    gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, glow[0].tex); gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, scene.tex);
    gl.uniform1f(final.u.uGlowAmt, s.glow ?? .16); gl.uniform1f(final.u.uExposure, s.exposure ?? 1); gl.uniform1f(final.u.uSeed, (s.time ?? 0) % 7 * 13.7);
    gl.uniform4fv(final.u.uShade, s.shade ?? [0, 0, 0, 0]); gl.uniform2f(final.u.uRes, W, H); gl.uniform3fv(final.u.uBase, s.base ?? [0, 0, 0]);
    gl.drawArrays(gl.TRIANGLES, 0, 3);
    gl.bindVertexArray(null);
  }
}
