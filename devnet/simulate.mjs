// SPDX-License-Identifier: MIT
// This routine is also embedded in the public lab. Only public addresses
// are used. The transaction has zeroed signatures and cannot be broadcast.
export async function simulate(words) {
  const config = {"storage":"Hsmam1HKiwkqozdA7TH66WaYV1ntgNwCV3mkFmtW2KpA","programAddress":"E3gRw5bkAoQ2CntJy6hnBVHr2HZ6UGqbjH6LmCTUsAct","digest":"135befd369c4f5bf3982ee925ad478f9bf74dd426d09c0e00261b690012c9b2c","payerKey":[98,168,152,73,20,209,23,61,86,43,60,193,22,2,73,9,227,88,20,6,9,156,106,163,121,225,247,207,253,10,57,167],"programKey":[193,215,172,215,1,159,40,246,195,120,197,170,165,164,128,74,40,10,25,212,11,32,77,139,65,137,26,42,23,95,132,229],"storageKey":[250,188,112,187,47,97,98,244,76,138,31,51,173,123,10,20,133,126,176,236,116,131,70,193,118,76,85,219,172,211,252,15]};
  const ensure = (ok, message) => {if (!ok) throw Error(message)};
  ensure(words.length===12 && Array.from(words).every(v=>[0,2,3,6].includes(v)), 'Invalid reports.');
  const bytes = s => Uint8Array.from(atob(s),c=>c.charCodeAt(0));
  const rpc = async (method, params=[]) => {
    const response=await fetch('https://api.devnet.solana.com',{
      method:'POST', credentials:'omit', redirect:'error', headers:{'Content-Type':'application/json'},
      body:JSON.stringify({jsonrpc:'2.0',id:1,method,params}),signal:AbortSignal.timeout(14000)
    });
    ensure(response.ok, 'Devnet returned HTTP '+response.status+'.');
    const reply=await response.json();
    ensure(reply.id===1 && 'result' in reply && !reply.error, 'Devnet did not return a result.');
    return reply.result;
  };
  const loader='BPFLoaderUpgradeab1e11111111111111111111111';
  const commitments={encoding:'base64',commitment:'finalized'};
  const [genesis,accounts]=await Promise.all([rpc('getGenesisHash'),
    rpc('getMultipleAccounts',[[config.programAddress,config.storage],commitments])]);
  ensure(genesis==='EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG','Unexpected network.');
  const [program,storage]=accounts.value;
  ensure(program?.executable && program.owner===loader && storage?.owner===loader && !storage.executable,
    'Program unavailable.');
  const p=bytes(program.data[0]),d=bytes(storage.data[0]);
  ensure(p.length===36 && new DataView(p.buffer).getUint32(0,true)===2 &&
    config.storageKey.every((x,i)=>p[i+4]===x) && new DataView(d.buffer).getUint32(0,true)===3,
    'Program address mismatch.');
  const hash=new Uint8Array(await crypto.subtle.digest('SHA-256',d.slice(45)));
  ensure(Array.from(hash,v=>v.toString(16).padStart(2,'0')).join('')===config.digest,
    'The deployed code differs from this version.');
  const data=new Uint8Array(760); data[0]=11;
  words.forEach((v,i)=>{data[i<9?472+32*i:736+8*(i-9)]=v});
  // Legacy transaction with one zeroed signature, one program and no instruction accounts.
  const wire=btoa(String.fromCharCode(1,...new Uint8Array(64),1,0,1,2,...config.payerKey,
    ...config.programKey,...new Uint8Array(32),1,1,0,248,5,...data));
  const {context,value}=await rpc('simulateTransaction',[wire,{...commitments,
    minContextSlot:accounts.context.slot,sigVerify:false,replaceRecentBlockhash:true}]);
  const out=value.returnData;
  ensure(!value.err && out?.programId===config.programAddress && out.data[1]==='base64',
    'Devnet simulation failed.');
  const b=bytes(out.data[0]);
  ensure(b.length>=17 && b.length<=24 && b[16]===11 && b.every((n,i)=>
    i===0 || i===8 ? [0,2,3,6].includes(n) : i===16 || n===0),'Unexpected return data.');
  return {nine:b[0],twelve:b[8],slot:context.slot,units:value.unitsConsumed};
}
