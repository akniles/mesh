'use strict';
// One ephemeral signaling session per foreground visit. Only the newcomer offers.
function mesh(token, endpoint, iceServers, receive, status) {
  const peers = new Map();
  const ws = new WebSocket(endpoint);
  let detached = false;
  const report = () => status([...peers.values()].filter(p=>p.channel?.readyState==='open').length);
  ws.onopen = async () => {
    const digest = await crypto.subtle.digest('SHA-256',new TextEncoder().encode('mesh/2:'+token));
    const join = Array.from(new Uint8Array(digest), b=>b.toString(16).padStart(2,'0')).join('');
    if (ws.readyState===1) ws.send(JSON.stringify({join}));
  };
  function drop(id) {
    const p = peers.get(id);
    if (!p) return;
    peers.delete(id);
    clearTimeout(p.timer);
    p.pc.close();
    report();
  }
  async function connect(id, offer) {
    if (peers.has(id) || peers.size>=7) return;
    const pc = new RTCPeerConnection({iceServers});
    const p = {pc, timer:setTimeout(()=>drop(id),30000)};
    peers.set(id,p);
    pc.onconnectionstatechange = () => { if (pc.connectionState==='failed') drop(id); };
    function bind(c) {
      if (c.label!=='mesh/2' || p.channel) return c.close();
      p.channel=c;
      c.onopen=()=>{clearTimeout(p.timer); report();};
      c.onclose=()=>drop(id);
      c.onmessage=e=>{
        if(typeof e.data!=='string' || e.data.length>8192) return;
        let m;
        try { m=JSON.parse(e.data); } catch {return;}
        if(m && typeof m.id==='string' && typeof m.text==='string') receive(m);
      };
    }
    if(offer) {
      pc.ondatachannel=e=>bind(e.channel);
      await pc.setRemoteDescription(offer);
    } else bind(pc.createDataChannel('mesh/2',{ordered:true}));
    await pc.setLocalDescription(offer ? await pc.createAnswer() : await pc.createOffer());
    // Non-trickle: a single SDP per direction includes all gathered candidates.
    if(pc.iceGatheringState!=='complete') await new Promise(resolve=>{
      const timer=setTimeout(resolve,6000);
      pc.onicegatheringstatechange=()=>{
        if(pc.iceGatheringState==='complete'){clearTimeout(timer);resolve();}
      };
    });
    if(ws.readyState===1 && peers.has(id)) ws.send(JSON.stringify({to:id,...pc.localDescription.toJSON()}));
  }
  ws.onmessage=e=>{
    const m=JSON.parse(e.data);
    if(m.peers) for(const id of m.peers) connect(id).catch(()=>drop(id));
    else if(m.type==='offer') connect(m.from,m).catch(()=>drop(m.from));
    else if(m.type==='answer') peers.get(m.from)?.pc.setRemoteDescription(m).catch(()=>drop(m.from));
  };
  ws.onclose=()=>{if(!detached && !peers.size) status(-1);};
  return {
    send(m) {
      const data=JSON.stringify(m);
      for(const {channel:c} of peers.values()) {
        if(c?.readyState==='open' && c.bufferedAmount<524288) c.send(data);
      }
    },
    detach(){detached=true;ws.close();},
    close(){this.detach();for(const id of peers.keys()) drop(id);}
  };
}
