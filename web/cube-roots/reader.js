'use strict';
(()=>{
 const sections=Array.from(document.querySelectorAll('#paper > section'));
 const links=Array.from(document.querySelectorAll('.contents nav a'));
 const label=document.createElement('label');
 label.className='page-chooser';
 label.append('Section');
 const cell=document.createElement('div');
 cell.className='select-wrap';
 const choose=document.createElement('select');
 choose.setAttribute('aria-label','Jump to section');
 for(const link of links)choose.add(new Option(link.textContent,link.hash));
 choose.addEventListener('change',()=>{location.hash=choose.value});
 cell.appendChild(choose);
 label.appendChild(cell);
 document.querySelector('.reader-side').appendChild(label);
 let current=-1,scheduled=false;
 function sync(){
   scheduled=false;
   let idx=0;
   for(const [i,section] of sections.entries())if(section.getBoundingClientRect().top<=window.innerHeight*.34)idx=i;
   if(current!==idx){
     current=idx;
     choose.selectedIndex=idx;
     for(const [i,a] of links.entries()){
        if(i===idx)a.setAttribute('aria-current','location');
        else a.removeAttribute('aria-current');
     }
   }
 }
 function update(){if(!scheduled){scheduled=true;window.requestAnimationFrame(sync)}}
 window.addEventListener('scroll',update,{passive:true});
 window.addEventListener('resize',update);
 window.addEventListener('load',update);
 sync();
})();
