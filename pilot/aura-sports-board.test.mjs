import test from 'node:test';
import assert from 'node:assert/strict';
import { mkdtemp, readFile, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { categories, makeBoard, writeBoard } from './aura-sports-board.mjs';

const asOf = '2026-12-11T00:00:00.000Z';
const key = 'local_test_only';
const ok = data => Response.json(data);
const blank = () => ok({ events: null });
const wait = async () => {};
const game = (league, id, extra = {}) => ({
  idLeague: league, idEvent: String(id), strEvent: 'Match ' + id,
  strTimestamp: '2026-12-12T00:00:00Z', strStatus: 'NS', ...extra,
});
function stub(fn) {
  return (url, init) => fn(url.searchParams.get('id'), url, init);
}
const opts = fn => ({ apiKey: key, asOf, wait, fetchImpl: stub(fn) });
const item = (board, id) => board.categories.find(c => c.id === id);

test('all ten unique feeds feed eight categories; development is explicit and secrets do not leak', async () => {
  let calls = 0;
  const config = opts((league,url,init) => {
    calls++;
    assert.equal(url.host, 'www.thesportsdb.com');
    assert.equal(url.pathname, '/api/v1/json/123/eventsnextleague.php');
    assert.equal(init.redirect, 'error');
    assert.ok(init.signal instanceof AbortSignal);
    return ok({ events: [game(league,42,{intHomeScore:'2',intAwayScore:'1'})] });
  });
  for (const apiKey of ['', '123', '../wrong', 'a b']) {
    await assert.rejects(makeBoard({...config, apiKey}), /production key/);
  }
  assert.equal(calls,0);
  const board = await makeBoard({...config, development:true});
  assert.equal(board.mode,'development');
  assert.equal(board.categories.length,8);
  assert.equal(calls,10);
  assert.equal(new Set(categories.flatMap(c=>c.leagues.map(([s])=>s))).size,10);
  assert.deepEqual(board.categories.map(c=>c.id),['nfl','nhl','nba','ncaa','wnba','mls','f1','mma']);
  assert.ok(board.categories.every(c=>c.status==='partial'));
  assert.equal(item(board,'ncaa').events.length,3);
  assert.deepEqual(Object.keys(item(board,'nfl').events[0]).sort(),['id','title','startUtc'].sort());
  assert.ok(!JSON.stringify(board).includes(key));
});

test('NCAA combines all three leagues before sorting, deduplicating and taking twenty', async () => {
  const fetchRows = (league, order) => {
    if (!['4479','4607','5789'].includes(league)) return blank();
    const games = Array.from({length:12}, (_,i)=>game(league,i+100,{
      strTimestamp:'2026-12-' + (12+i) + 'T12:00:00Z',
    }));
    games.push(games[0]);
    return ok({events:order==='reverse'?games.reverse():games});
  };
  const a = await makeBoard(opts(league=>fetchRows(league,'forward')));
  const b = await makeBoard(opts(league=>fetchRows(league,'reverse')));
  assert.deepEqual(a,b);
  const ncaa = item(a,'ncaa');
  assert.equal(ncaa.status,'ok');
  assert.equal(ncaa.events.length,20);
  assert.deepEqual(ncaa.events.slice(0,3).map(e=>e.id),
    ['thesportsdb:4479:100','thesportsdb:4607:100','thesportsdb:5789:100']);
  assert.equal(ncaa.events[19].id,'thesportsdb:4607:106');
  assert.deepEqual(item(a,'wnba').events,[]);
  assert.equal(item(a,'wnba').status,'ok');
});

test('strict UTC dates, exclusion of past/live/postponed and omission of ambiguous rows', async () => {
  const rows=[
    game('4380',1,{strTimestamp:'2026-12-11T02:00:00+02:00'}),
    game('4380',2,{strTimestamp:'2026-12-10T21:15:00-04:00'}),
    game('4380',3,{strTimestamp:null,dateEvent:'2027-01-01',strTime:'01:02'}),
    game('4380',4,{strTimestamp:'2027-02-30T01:00:00Z'}),
    game('4380',5,{strTimestamp:null,dateEventLocal:'2027-01-01',strTimeLocal:'04:00:00'}),
    game('4380',6,{strStatus:'FT'}),
    game('4380',7,{strPostponed:'yes'}),
    game('4380',8,{strStatus:'live'}),
    game('4380',9,{strStatus:'unrecognized'}),
    game('4380',10,{strTimestamp:'2026-12-01T00:00:00Z'}),
    game('4380',11,{strTimestamp:'2027-01-01T00:00:00+15:66'}),
    game('4380',12,{strEvent:null}),
    game('4380',13,{strEvent:'One title'}),
    game('4380',13,{strEvent:'Conflicting title'}),
    game('0000',14),
  ];
  const board=await makeBoard(opts(league=>league==='4380'?ok({events:rows}):blank()));
  const nhl=item(board,'nhl');
  assert.equal(nhl.status,'partial');
  assert.deepEqual(nhl.events.map(e=>[e.id,e.startUtc]),[
    ['thesportsdb:4380:2','2026-12-11T01:15:00.000Z'],
    ['thesportsdb:4380:3','2027-01-01T01:02:00.000Z'],
  ]);
});

test('retries temporary statuses, preserves empty slates, flags individual feed outages', async () => {
  const calls = new Map(), delays=[];
  const config=opts((league,url)=>{
    const times=(calls.get(league)??0)+1;
    calls.set(league,times);
    if (league==='4607') throw new Error('private upstream detail '+url);
    if (league==='5789') return new Response('disabled',{status:403});
    if (league==='4387' && times===1) return new Response('',{status:429,headers:{'retry-after':'1'}});
    if (league==='4391') return new Response('',{status:403});
    if (league==='4443') return ok({error:'key='+key,events:null});
    if (league==='4370') return ok({events:[{idLeague:'wrong'}]});
    return blank();
  });
  const board=await makeBoard({...config,wait:async delay=>delays.push(delay)});
  assert.equal(item(board,'nfl').status,'unavailable');
  assert.equal(item(board,'f1').status,'unavailable');
  assert.equal(item(board,'mma').status,'unavailable');
  assert.equal(item(board,'nba').status,'ok');
  assert.equal(item(board,'ncaa').status,'partial');
  assert.deepEqual(item(board,'ncaa').feeds.map(f=>f.status),['ok','unavailable','unavailable']);
  assert.equal(calls.get('4391'),1);
  assert.equal(calls.get('4387'),2);
  assert.equal(calls.get('4607'),2);
  assert.equal(calls.get('5789'),1);
  assert.ok(delays.includes(1000));
  assert.ok(!JSON.stringify(board).includes(key));
});

test('provider protocol failure leaves existing output untouched; successful write is loadable',async ()=>{
  const temp=await mkdtemp(join(tmpdir(),'aura-feed-test-'));
  try {
    const path=join(temp,'snapshot.json');
    const full=await writeBoard(path,opts(league=>ok({events:[game(league,22)]})));
    assert.deepEqual(JSON.parse(await readFile(path,'utf8')),full);
    await assert.rejects(writeBoard(path,opts(()=>ok({}))), /All schedule feeds unavailable/);
    assert.deepEqual(JSON.parse(await readFile(path,'utf8')),full);
    await assert.rejects(writeBoard(path,opts(()=>new Response('server broken',{status:200}))),
      /All schedule feeds unavailable/);
    assert.deepEqual(JSON.parse(await readFile(path,'utf8')),full);
  } finally {
    await rm(temp,{recursive:true,force:true});
  }
});


test('rate limits without a Retry-After wait one minute and a second throttle pauses the provider', async () => {
  const delays=[], calls=[];
  let n=0;
  const config=opts(league=>{
    calls.push(league);
    if (league==='4391') return blank();
    if (league==='4380') {
      n++;
      return n === 1 ? new Response('',{status:429}) : blank();
    }
    return new Response('',{status:429,headers:{'retry-after':'60'}});
  });
  const board=await makeBoard({...config,wait:async d=>delays.push(d)});
  assert.deepEqual(delays,[60000]);
  assert.deepEqual(calls,['4391','4380','4380','4387']);
  assert.equal(item(board,'mma').status,'unavailable');
  assert.deepEqual(item(board,'mma').feeds[0].warnings,['http_429']);
});
