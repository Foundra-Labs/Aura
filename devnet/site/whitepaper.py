"""Build the Aura V11 white paper with Python, ReportLab and Open Sans.
On Debian use fonts-open-sans and python3-reportlab. Run python3 whitepaper.py.
Use OPEN_SANS_DIR to override the font location. No network or input data required.
"""
from pathlib import Path
from os import environ
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib import colors
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph

OUT = Path(__file__).resolve().parent / 'Aura-V11-Whitepaper.pdf'
FONT = Path(environ.get('OPEN_SANS_DIR', '/usr/share/fonts/truetype/open-sans'))
for name, weight in [('O','Regular'),('B','Bold')]:
    pdfmetrics.registerFont(TTFont(name,str(FONT/('OpenSans-'+weight+'.ttf'))))
pdfmetrics.registerFontFamily('O',normal='O',bold='B',italic='O',boldItalic='B')
tag='aura-v11-reserve-research-v1'
repo='https://github.com/Foundra-Labs/Aura/'
release=repo+'releases/tag/'+tag
root=repo+'blob/'+tag+'/'
lab='https://markets.foundraaura.com/research/settlement/v11/'
paper=lab+'Aura-V11-Whitepaper.pdf'
W,H=612,792
L=46
A=W-2*L
environ['SOURCE_DATE_EPOCH']='1797638400'  # Research release date, UTC
c=canvas.Canvas(str(OUT),pagesize=(W,H),pageCompression=1,invariant=1)
c.setTitle('Aura V11 | Reserve observers and settlement under correlated evidence')
c.setAuthor('Foundra Labs LLC')
c.setCreator('Foundra Labs LLC')
c.setSubject('How many additional reports suffice for a decision under correlated observation errors?')
navy='#102737'; ink='#24394A'; muted='#4F6572'; teal='#00685E'; mint='#C2F9E6'; sea='#E7F6F2'
red='#953D29'; peach='#FCEDE4'; gray='#F0F4F6'; line='#CCDBDF'; white='#FFFFFF'
def col(x): return colors.HexColor(x)
def box(x,y,w,h,color):
    c.setFillColor(col(color))
    c.rect(x,H-y-h,w,h,fill=1,stroke=0)
def text(x,y,s,size=11,font='O',color=ink,align='left',url=None):
    w=pdfmetrics.stringWidth(s,font,size)
    x=x-(w if align=='right' else w/2 if align=='center' else 0)
    assert x>=0 and x+w<=W+0.01, (s,x,w)
    c.setFillColor(col(color))
    c.setFont(font,size)
    c.drawString(x,H-y,s)
    if url:
        c.linkURL(url,(x,H-y-2,x+w,H-y+size),relative=0,thickness=0)
        box(x,y+2,w,.45,color)
def para(y,s,x=L,w=A,size=11,lead=16.4,color=ink,end=None):
    p=Paragraph(s,ParagraphStyle('Body',fontName='O',fontSize=size,leading=lead,textColor=col(color)))
    _,h=p.wrap(w,800)
    p.drawOn(c,x,H-y-h)
    if end and y+h>end: print('OVERFLOW',n,s[:40],round(y+h,1),end)
    return y+h
def title(y,s): text(L,y,s,14.6,'B',navy)
def note(y,s,src):
    text(L,y,s,9.3,'B',teal,url=root+src)
def rule(y): box(L,y,A,.7,line)
def page(k,section,name,hero=False):
    global n
    n=k
    if hero: box(0,0,W,239,navy)
    accent=mint if hero else teal
    fg=white if hero else navy
    box(L,31,4,14,accent);box(L+7,35,4,10,accent);box(L+14,27,4,18,accent)
    text(L+28,44,'AURA   /   V11',12.5,'B',fg)
    text(W-L,43,section.upper(),9.3,'B',accent,'right')
    box(L,59,A,.7,'#486273' if hero else line)
    if not hero: text(L,103,name,24.3,'B',navy)
    c.bookmarkPage('p'+str(n))
    c.addOutlineEntry(name,'p'+str(n),level=0,closed=False)
    rule(742)
    text(L,763,'Foundra Labs LLC',9.1,'B',navy)
    text(L+100,763,'December 2026',9,'O',muted)
    text(354,763,'Aura V11 white paper',9,'O',teal,url=paper)
    text(W-L,763,'0'+str(k)+'   /   05',9.3,'B',navy,'right')
def table(y,widths,rows,nums=(),height=30,size=10):
    assert sum(widths)==A
    for i,row in enumerate(rows):
        box(L,y,A,height,navy if i==0 else (gray if i%2 else white))
        x=L
        for j,(s,w) in enumerate(zip(row,widths)):
            font='B' if i==0 or j==0 else 'O'
            sz=size if i else size-.5
            assert pdfmetrics.stringWidth(s,font,sz)<w-13, (s,w)
            text(x+w-10 if j in nums else x+10,y+height/2+sz*.34,s,sz,font,white if i==0 else ink,'right' if j in nums else 'left')
            x+=w
        y+=height
    rule(y)

page(1,'Technical white paper','Reserve observers and correlated evidence',True)
text(L,103,'Reserve observers and settlement',28,'B',white)
text(L,139,'under correlated evidence',28,'B',white)
para(161,'Five observers can sign the same wrong score. How much more evidence does a prediction market need before it can safely pick a winner?',w=495,size=14,lead=21,color=mint,end=231)
title(277,'One wrong scoreboard, five valid signatures')
para(291,'Did Team A win? In our synthetic match, A won 3-1. Five observers saw resized copies of a scoreboard that said 1-3. Each signed No with a distinct key. Three others reported Yes. One stayed silent.',end=350)
for j,(group,vals) in enumerate([('GROUP A',['No','No','Yes']),('GROUP B',['Yes','No','No']),('GROUP C',['No','Yes','Silent'])]):
    x=L+180*j
    text(x,372,group,9.3,'B',muted)
    for k,val in enumerate(vals):
        bg,fg={'Yes':(sea,teal),'No':(peach,red),'Silent':(gray,muted)}[val]
        box(x+k*54,382,51,31,bg)
        text(x+k*54+25.5,402,val,10.3,'B',fg,'center')
para(429,'If Yes won, five reports were wrong. If No won, only three were wrong. Both answers fit a rule that allows five errors. In a local Solana test, the earlier V10 rule allowed four errors across three groups. It paid No. <b>V11 kept all 8,365,440 lamports in escrow.</b> Even a final Yes report would leave V11 waiting.',end=506)
rule(514)
title(545,'How many responses settle the question?')
para(557,'We proved two bounds in Lean for a separate model with extra observers chosen before the event. Both depend on the limits on reporting errors defined on page 2.',end=599)
for j,(v,copy) in enumerate([('11','responses suffice when exactly five primary errors span all three groups.'),('12','responses suffice in every covered case. Some cases require all twelve.')]):
    x=L+265*j
    box(x,608,255,77,sea)
    text(x+12,656,v,29,'B',teal)
    para(623,copy,x+63,183,10.2,14.7,end=683)
text(L,716,'Review the claims',9.8,'B',teal,url=root+'CLAIMS.md')
text(225,716,'Open the research release',9.8,'B',teal,url=release)
text(W-L,716,'Try the examples',9.8,'B',teal,'right',lab)
c.showPage()

page(2,'01    /    Decision rule','When can nine reports justify payment?')
para(125,'Fix the event terms and nine seats before observation. Assign three seats to each of groups A, B and C. Each seat may report Yes, No or Tie, or stay silent. A report is wrong if it disagrees with the true outcome. Five copies of one mistake count as five errors.',end=195)
title(211,'Two ways an outcome can fit')
para(224,'Test each candidate against the same reports. Keep it if either condition holds. The two allowances cannot be added together.',end=263)
for i,(label,body) in enumerate([('At most five errors','Across the full roster, at most five reports contradict the candidate. Count any reserve errors toward the same five.'),('Errors in two groups','All contradictions fall in at most two original groups. At least one group has no contradiction, even if silent. Any responding reserves must agree with the candidate.')]):
    y=274+i*78
    box(L,y,A,73,sea if i==0 else gray)
    text(L+12,y+40,label,11,'B',teal if i==0 else navy)
    para(y+(15 if i else 22),body,L+160,346,10.35,14,end=y+70)
title(455,'The nine-seat program')
para(467,'The program uses only the original groups. A single outcome must fit, and it must also be the only one with at least four votes. Because the model assumes that the truth fits, the sole remaining outcome must be true. This reasoning covers a tie as well as a winner.',end=527)
para(529,'The program checks before locking the event, finalizing the market and releasing funds to either bettor. A failed check rejects the supported instruction and preserves the modeled state. Fees are separate. A deadline supplies no evidence, so a market can remain pending indefinitely.',end=609)
title(624,'Why a 5-4 split can force a wait')
para(637,'Fill the silent seat on page 1 with Yes. The same nine reports fit either winner. A rule that sees only those reports must give the same answer in both cases. Any payment or tie refund would be wrong in at least one. A safe rule must wait.',end=701)
note(720,'Lean proof   /   Model.correct','Foundra/AuraFiveModel.lean')
text(255,720,'mustWait and fiveAgreeHold',9.3,'B',teal,url=root+'Foundra/AuraFiveBoundary.lean')
text(W-L,720,'rejectRelease',9.3,'B',teal,'right',root+'Foundra/AuraFiveSettlement.lean')
c.showPage()

page(3,'02    /    Reserve observers','Why the bounds are 11 and 12')
para(123,'Add reserve seats to the roster before seeing the reports. The reserve rule returns the sole outcome that fits, or waits. It has no four-vote requirement and cannot move money. It sees the ordered reports without knowing the truth or which observers failed.',end=182)
title(205,'Eleven responses for the five-error case')
para(217,'Suppose exactly five primary reports are wrong, with errors in all three groups. This rules out the second condition on page 2. All five errors have occurred, so each responding reserve must be correct. At eleven responses, at least six support the truth, including a reserve. Each rival has six contradictions and a reserve against it. Neither condition can save it.',end=300)
para(300,'Ten can still be ambiguous. Add two Yes reports to the eight on page 1 and the result is five Yes and five No. Either winner fits. A third Yes from a reserve settles it.',end=356)
title(372,'Twelve responses for every covered case')
para(384,'Let groups A and B each report three Yes votes. Group C and two reserves all report No. With eleven responses, Yes fits because five reports disagree. No also fits because the six contradictions come from only two groups. A third reserve reporting No eliminates Yes.',end=452)
para(456,'For any two distinct candidates, each response contradicts at least one of them. A candidate that fits can have at most six contradictions. With twelve responses, two candidates could fit only if both had six. Then both would require every responding reserve to agree with them. At least three reserves responded, so this is impossible.',end=546)
table(549,[277,120,123],[['Required guarantee','Responses','Roster size'],['Decide the target case, stay safe elsewhere','11','11 + e'],['Decide correctly in every covered case','12','12 + e']],nums=(1,2),height=28,size=10.1)
para(648,'Both guarantees assume a covered world. With at most <b>e</b> absences anywhere, add <b>e</b> seats before observation. These are worst-case minima for rules using only the reports. Some views resolve sooner.',size=10.5,lead=15.4,end=703)
note(720,'Lean proof   /   Reserve.earlyIff and Reserve.solvableIff','Foundra/AuraFiveReserve.lean')
text(W-L,720,'elevenThenTwelve',9.3,'B',teal,'right',root+'Foundra/AuraFiveBoundary.lean')
c.showPage()

page(4,'03    /    Evidence and limits','What the experiments establish')
para(123,'Each seat has four possible states, including silence. We enumerated every ordered pattern for nine and twelve seats. A covered world pairs one pattern with one true outcome allowed by the model. A pattern with two possible winners therefore counts twice.',end=183)
table(195,[157,106,123,134],[['Rule','Patterns','Covered worlds','Wrong decisions'],['Nine-seat guard','262,144','591,360','0'],['Reserve rule, 12 seats','16,777,216','19,525,632','0']],nums=(1,2,3),height=28)
para(293,'A rule can avoid an error by waiting. The nine-seat guard left 218,455 of the 262,144 patterns pending. In 162 of these, only one classification fit but the vote requirement blocked it. For example, Tie, Tie, Tie in A, No, No, Yes in B and No, Yes, Yes in C leave only Tie, with three votes.',end=373)
para(374,'At eleven responses the reserve rule decided all 72,576 covered worlds with exactly five primary errors across three groups. It left 216 other covered worlds unresolved. At twelve it decided all 106,515 covered worlds. These counts do not estimate real-world probabilities.',end=444)
title(466,'Local Solana execution')
para(478,'Each LiteSVM batch ran 16 V11 cases and five V10 controls in both payment orders. The test checked 42 local banks and 7,476 expected transaction rejections per batch. The compiled nine-seat program also paid Yes correctly when A and B each reported Yes, No, Tie and C reported Yes, Yes, No. The five wrong reports in this case split between No and Tie.',end=559)
box(L,568,A,120,peach)
text(L+13,593,'A failure beyond the guarantee',13,'B',red)
para(604,'Suppose Yes won and every group reports No, No, Yes. Six false reports span all three groups. Lean proves that V11 accepts No, and the local bank paid No. Signatures and Proof of Touch receipts can bind observations to keys. They cannot establish independent sources, distinct people or the actual score.',L+13,A-26,10.6,15.5,end=683)
note(720,'Data   /   Nine seats','proof/five/grid.json')
text(187,720,'Reserves',9.3,'B',teal,url=root+'proof/five/reserve.json')
text(296,720,'Bank results',9.3,'B',teal,url=root+'proof/five/bank.json')
text(W-L,720,'Lean proof   /   outsideModel',9.3,'B',teal,'right',root+'Foundra/AuraFiveSettlement.lean')
c.showPage()

page(5,'04    /    Reproducibility','How to check the results')
text(L,133,'Download the tagged source',11,'B',teal,url=repo+'archive/refs/tags/'+tag+'.zip')
text(W-L,133,tag,10.2,'Courier',muted,'right')
para(149,'Use Linux with Elan, Lean 4.36.0, Python 3.12 and Node 24. From the extracted directory, run the first block offline with the toolchain installed. The second block rebuilds the programs and runs two batches of local tests. It needs Git, npm and cached packages or network access.',end=216)
box(L,224,A,168,navy)
for i,(section,commands) in enumerate([('01    VERIFY FILES AND REPLAY',['sha256sum -c SHA256SUMS','python3 -B proof/five/reproduce.py --replay','python3 -B examples/check-claims.py']),('02    REBUILD AND TEST',['npm ci --ignore-scripts','python3 -B proof/five/reproduce.py --experiment','python3 -B examples/check-claims.py --rebuild'])]):
    y=245+79*i
    text(L+14,y,section,9,'B',mint)
    for j,cmd in enumerate(commands): text(L+14,y+17+15*j,cmd,10.5,'Courier',white)
para(406,'Two independent checkers, leanchecker-paranoid and lean4lean, check the exported proofs. The main export covers 95 named terms and the supplement adds three. Rebuilding checks the pinned hashes, including the 38,144-byte nine-seat executable. The local test identities are public fixtures. Never fund them.',end=479)
para(481,'The proof assumes valid account and report correspondence. Payment results require a funded, frozen and accepted market and the specified account and execution conditions. The checks establish neither transaction inclusion nor equivalence across every Solana runtime execution.',end=549)
title(571,'References and reuse')
for i,(s,url) in enumerate([
('Foundra Labs LLC. Aura V11 research release, Lean source and verification instructions.',release),
('Foundra Labs LLC. Claims, proof scope and counterexamples.',root+'CLAIMS.md'),
('Yang. Secure message transmission in the general adversary model (2011), pp. 21, 29, 102.','https://discovery.ucl.ac.uk/id/eprint/1334691/1/1334691.pdf'),
('Breidenbach et al. Chainlink 2.0 (2021), pp. 70-71, 92.','https://research.chain.link/whitepaper-v2.pdf'),
('Park, Bastani and Kim. ACon², section 4.1.','https://arxiv.org/pdf/2211.09330v3')]):
    text(L,593+i*17,'0'+str(i+1),9.0,'B',muted)
    text(L+24,593+i*17,s,9.6,'O',teal,url=url)
para(682,'Please cite Foundra Labs LLC, Aura V11, version '+tag+'. Foundra code is MIT licensed. Preserve the applicable notices. The team used AI assistance in design, programming, proofs, testing and documentation.',size=9.4,lead=13.8,color=muted,end=732)
c.showPage()
c.save()
print(OUT,OUT.stat().st_size)
