const byId = id => document.getElementById(id);
const categoryIds = ['nfl', 'nhl', 'nba', 'ncaa', 'wnba', 'mls', 'f1', 'mma'];
const validStatuses = new Set(['ok', 'partial', 'unavailable']);
const day = 24 * 60 * 60 * 1000;
const utcDay = new Intl.DateTimeFormat('en-US', {
  timeZone: 'UTC', weekday: 'short', month: 'short', day: 'numeric', year: 'numeric',
});
const utcTime = new Intl.DateTimeFormat('en-GB', {
  timeZone: 'UTC', hour: '2-digit', minute: '2-digit', hourCycle: 'h23',
});
let board;
let loading = false;
let refreshFailed = false;

function cell(tag, value) {
  const element = document.createElement(tag);
  element.textContent = value;
  return element;
}

function usableBoard(data) {
  if (!data || !Number.isFinite(Date.parse(data.asOf)) || !Array.isArray(data.categories)) return false;
  return data.categories.length === categoryIds.length && categoryIds.every(id => {
    const group = data.categories.find(item => item?.id === id);
    return group && typeof group.label === 'string' && validStatuses.has(group.status) &&
      Array.isArray(group.feeds) && Array.isArray(group.events) && group.events.length <= 20 &&
      group.events.every(event => typeof event?.title === 'string' && Number.isFinite(Date.parse(event.startUtc)));
  });
}

function updateNotice() {
  const notice = byId('notice');
  if (!board) {
    notice.textContent = loading ? 'Loading schedule…' : 'No sports schedule is available yet. You can try again with Refresh.';
    return;
  }
  const instant = new Date(board.asOf);
  const stamp = utcDay.format(instant) + ' at ' + utcTime.format(instant) + ' UTC.';
  const old = Date.now() - instant.getTime() >= day;
  const messages = [old ? 'Last available schedule from ' + stamp + ' A newer daily update is due.' : 'Schedule as of ' + stamp];
  if (board.mode === 'development') messages.push('Development feed with limited coverage.');
  if (refreshFailed) messages.push('Refresh failed. Showing the last schedule received.');
  notice.textContent = messages.join(' ');
}

function currentGroup() {
  const id = location.hash.slice(1);
  return board.categories.find(group => group.id === id) ?? board.categories.find(group => group.id === 'nfl');
}

function showCategory() {
  if (!board) return;
  const group = currentGroup();
  for (const link of byId('categories').querySelectorAll('a')) {
    if (link.hash === '#' + group.id) link.setAttribute('aria-current', 'true');
    else link.removeAttribute('aria-current');
  }
  byId('league').textContent = group.label;
  const labels = group.feeds.map(feed => {
    if (feed.status === 'unavailable') return feed.label + ' (unavailable)';
    if (feed.status === 'partial') return feed.label + ' (partial)';
    return feed.label;
  });
  byId('coverage').textContent = labels.length > 1 || group.id === 'mma' ? labels.join(' / ') : '';
  const badge = byId('category-status');
  const count = group.events.length;
  badge.textContent = group.status === 'unavailable' ? 'Feed unavailable' :
    group.status === 'partial' ? 'Partial coverage' : count === 1 ? '1 event' : count + ' events';
  badge.toggleAttribute('data-warning', group.status !== 'ok');
  const empty = byId('empty');
  empty.hidden = count > 0;
  empty.textContent = group.status === 'unavailable' ? 'The schedule source did not supply this category.' :
    group.status === 'partial' ? 'Some schedule data is missing. The available feed returned no upcoming events.' :
      'The source listed no upcoming events for this category at the last update.';
  byId('games').hidden = !count;
  byId('caption').textContent = group.label + ' schedule ordered by start time in UTC';
  const rows = document.createDocumentFragment();
  for (const event of group.events) {
    const row = document.createElement('tr');
    const title = cell('th', event.title);
    title.scope = 'row';
    const instant = new Date(event.startUtc);
    row.append(title, cell('td', utcDay.format(instant)), cell('td', utcTime.format(instant)));
    rows.append(row);
  }
  byId('rows').replaceChildren(rows);
}

function showBoard() {
  byId('snapshot').hidden = false;
  const nav = byId('categories');
  if (!nav.children.length) {
    for (const id of categoryIds) {
      const group = board.categories.find(item => item.id === id);
      const link = cell('a', group.label);
      link.href = '#' + id;
      nav.append(link);
    }
  }
  byId('source').textContent = 'Schedule source: ' + board.source;
  showCategory();
}

async function refresh() {
  if (loading) return;
  loading = true;
  byId('refresh').disabled = true;
  updateNotice();
  try {
    const response = await fetch('/api/sports-schedule', {
      headers: { accept: 'application/json' }, cache: 'no-store', signal: AbortSignal.timeout(15000),
    });
    if (!response.ok) throw new Error('Schedule unavailable');
    const next = await response.json();
    if (!usableBoard(next)) throw new Error('Schedule unavailable');
    board = next;
    refreshFailed = false;
    showBoard();
  } catch {
    refreshFailed = true;
  } finally {
    loading = false;
    byId('refresh').disabled = false;
    updateNotice();
  }
}

window.addEventListener('hashchange', showCategory);
byId('refresh').hidden = false;
byId('refresh').addEventListener('click', refresh);
document.addEventListener('visibilitychange', () => {
  if (document.visibilityState === 'visible') refresh();
});
setInterval(() => {
  if (document.visibilityState === 'visible') refresh();
}, 15 * 60 * 1000);
refresh();
