'use strict';
(()=>{
 const panel=document.querySelector('.pa-menu');
 if(panel){
    document.addEventListener('click',e=>{
       if(!panel.contains(e.target)||e.target.closest('.pa-choices a'))panel.open=false;
    });
    panel.addEventListener('keydown',e=>{
       if(e.key==='Escape'&&panel.open){panel.open=false;panel.querySelector('summary').focus()}
    });
    panel.addEventListener('focusout',e=>{if(e.relatedTarget&&!panel.contains(e.relatedTarget))panel.open=false});
 }
 // Old bookmarks into the covering work follow its dedicated article.
 function oldLocation(){
    if(!document.body.classList.contains('research-index'))return;
    const h=location.hash;
    if(['#result','#experiment','#verify','#bits','#anchor','#commands','#feedback','#branch','#jump','#miss','#new','#copy'].includes(h)){
       location.replace('covering.html'+h);
    }
    if(h==='#conjectures'||h==='#papers')document.getElementById('research').scrollIntoView();
 }
 window.addEventListener('hashchange',oldLocation);oldLocation();
})();
