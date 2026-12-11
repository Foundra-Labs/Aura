# Reviewed USGS earthquake replay

**Did the reviewed USGS catalog edition of the July 2019 Ridgecrest earthquake report a magnitude of at least Mw 7.10?** This historical example returns **Yes**. The catalog reported 7.1, which equals the threshold at the captured precision.

| Field | Locked value |
| --- | --- |
| USGS catalog event ID | `ci38457511` |
| Occurred at UTC | `2019-07-06T03:19:53.040Z` |
| Catalog row update at UTC | `2026-12-03T15:28:54.745Z` |
| Origin network and magnitude source | `ci` |
| Event type, magnitude type and status | `earthquake`, `mw`, `reviewed` |
| CSV response SHA-256 | `b744f2196571408e4d754fbc80eb032637541880b86006bf9ff90ddc694b329b` |

The bundled fixture is the 353-byte response captured on December 11, 2026. The [USGS catalog service](https://earthquake.usgs.gov/fdsnws/event/1/) supplies the [exact event CSV](https://earthquake.usgs.gov/fdsnws/event/1/query?format=csv&eventid=ci38457511) and [catalog event page](https://earthquake.usgs.gov/earthquakes/eventpage/ci38457511).

## Repeat the check

With Node 24 and the repository’s pinned Lean toolchain installed, run the following from the Aura checkout. Once Lake has its pinned dependency, the replay runs offline.

```bash
set -o pipefail
lake build Foundra.AuraEarthquakeOracle
node --test pilot/aura-usgs-earthquake-replay.test.mjs
node pilot/aura-usgs-earthquake-replay.mjs | lake env lean --run AuraEarthquakeOracleCLI.lean
```

The expected final line is `yes`. The Node tool checks the exact capture hash and parses the magnitude as integer hundredths. The Lean policy yields Yes exactly when the observation matches the locked archive fields and the integer magnitude meets the threshold. A matched record below the threshold yields No. A mismatched source, event, edition, type or review status stays unresolved. The Lean checks include the equality case, the adjacent threshold, and changed event, update time, source and review status.

To compare a fresh response from the publisher with the pinned capture, run this read-only check separately.

```bash
capture="$(mktemp)"
curl --fail --silent --show-error --max-time 15 \
  'https://earthquake.usgs.gov/fdsnws/event/1/query?format=csv&eventid=ci38457511' \
  -o "$capture"
node pilot/aura-usgs-earthquake-replay.mjs "$capture" | lake env lean --run AuraEarthquakeOracleCLI.lean
```

A publisher update can change the downloaded bytes. A changed capture is rejected, and the bundled edition remains replayable. The catalog timestamp describes the observed row update. The replay makes no claim about first publication or every intervening revision. The offline verifier trusts the pinned HTTPS capture and the catalog publisher. The CSV carries no publisher signature, and the Lean CLI alone assumes its caller supplied a checked observation.

This development example has no paid feed, connected wallet, settlement, or on-chain writes.
