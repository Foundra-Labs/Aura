const sourceUrl = "https://www.senate.gov/legislative/LIS/roll_call_lists/vote_menu_119_2.xml";
const scheduleUrl = "https://www.senate.gov/legislative/2026_schedule.htm";
const closesAt = "2026-12-14T05:00:00Z";
const resolvesAfter = "2026-12-18T05:00:00Z";
const captureThrough = "2027-01-01T05:00:00Z";
const maxCaptureBytes = 2 * 1024 * 1024;

const ruleData = Object.freeze({
  version: "us-senate-roll-call-count/v1",
  congress: 119,
  session: 2,
  year: 2026,
  windowStart: "2026-12-14",
  windowEnd: "2026-12-16",
  laterVoteOnOrAfter: "2026-12-17",
  minimumVotes: 2,
  dateBasis: "official Senate vote date (America/New_York)",
  scheduleUrl,
});

const months = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"];
const summaryStart = /^<\?xml version="1\.0" encoding="UTF-8"\?>\s*<vote_summary>\s*<congress>119<\/congress>\s*<session>2<\/session>\s*<congress_year>2026<\/congress_year>\s*<votes>\s*/;
const summaryEnd = /<\/votes>\s*<\/vote_summary>\s*$/;
const xmlText = "(?:[^<&]|&(?:amp|lt|gt|apos|quot|#[0-9]{1,8}|#x[0-9A-Fa-f]{1,8});)*";
const textElement = (tag) => `<${tag}>${xmlText}</${tag}>`;
const question = `<question>${xmlText}(?:${textElement("measure")}${xmlText})?</question>`;
const matterFields = [textElement("issue"), question, textElement("result")].join("\\s*");
const enBloc = `<en_bloc>\\s*(?:<matter>\\s*${matterFields}\\s*</matter>\\s*)+</en_bloc>`;
const votePattern = [
  "<vote>",
  "<vote_number>([0-9]{5})</vote_number>",
  "<vote_date>([0-9]{2})-([A-Z][a-z]{2})</vote_date>",
  `(?:${matterFields}|${enBloc})`,
  "<vote_tally>\\s*<yeas>[0-9]{1,3}</yeas>\\s*<nays>[0-9]{1,3}</nays>\\s*</vote_tally>",
  textElement("title"),
  "</vote>",
].join("\\s*") + "\\s*";

function dateLabel(dayText, monthText) {
  const day = Number(dayText);
  const month = months.indexOf(monthText);
  if (month < 0 || day < 1 || day > new Date(Date.UTC(ruleData.year, month + 1, 0)).getUTCDate()) {
    throw new Error("The Senate index contains an invalid vote date.");
  }
  return `${ruleData.year}-${String(month + 1).padStart(2, "0")}-${dayText}`;
}

function replay(bytes) {
  if (!(bytes instanceof Uint8Array) || bytes.byteLength > maxCaptureBytes) {
    throw new Error("Expected a bounded raw Senate XML capture.");
  }
  if (bytes.byteLength === 0) return null;

  const xml = new TextDecoder("utf-8", { fatal: true }).decode(bytes);
  const opening = summaryStart.exec(xml);
  const closing = summaryEnd.exec(xml);
  if (!opening || !closing || closing.index < opening[0].length) {
    throw new Error("The Senate capture does not match the required Congress, session and year.");
  }

  const voteList = xml.slice(opening[0].length, closing.index);
  const voteReader = new RegExp(votePattern, "y");
  let lastNumber = Infinity;
  let lastDate = "9999-12-31";
  let witnessedLaterVote = false;
  let count = 0;
  while (voteReader.lastIndex < voteList.length) {
    const row = voteReader.exec(voteList);
    if (!row) throw new Error("The Senate capture contains a malformed or partial vote record.");

    const number = Number(row[1]);
    const date = dateLabel(row[2], row[3]);
    if (number === 0 || (Number.isFinite(lastNumber) && number !== lastNumber - 1) || date > lastDate) {
      throw new Error("The Senate index must contain unique, contiguous vote numbers in descending date order.");
    }
    lastNumber = number;
    lastDate = date;

    if (date >= ruleData.laterVoteOnOrAfter) witnessedLaterVote = true;
    if (date >= ruleData.windowStart && date <= ruleData.windowEnd) count += 1;
  }
  if (lastNumber !== 1) throw new Error("The Senate capture does not include the complete index through vote 00001.");
  if (!witnessedLaterVote) return null;

  return {
    verdict: count >= ruleData.minimumVotes ? "yes" : "no",
    displayValue: `${count} recorded roll-call ${count === 1 ? "vote" : "votes"}`,
  };
}

export const civicsEvent = Object.freeze({
  id: "senate-roll-calls-2026-12-14-16",
  category: "Politics",
  question: "Will the U.S. Senate record at least two roll-call votes from Dec. 14 through Dec. 16?",
  sourceLabel: "U.S. Senate · 119th Congress, 2nd Session roll-call index",
  sourceUrl,
  closesAt,
  resolvesAfter,
  captureThrough,
  rule: "Count distinct vote numbers in the official U.S. Senate index dated Dec. 14–16, 2026, inclusive. Yes for two or more. No for fewer than two. A complete index must contain a later vote dated Dec. 17 or after. If no such edition is available by the end of Dec. 31 Eastern, the outcome remains unresolved. The Senate's schedule is tentative.",
  ruleData,
  replay,
});
