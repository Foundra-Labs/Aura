import Foundra

/-- info: 'Foundra.AuraProofMarket.conflictingQuorumsImpossible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Foundra.AuraProofMarket.conflictingQuorumsImpossible

/-- info: 'Foundra.AuraProofMarket.acceptedVerdictExactlyQuorum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Foundra.AuraProofMarket.acceptedVerdictExactlyQuorum

/-- info: 'Foundra.AuraProofMarket.reportWindowMatchesDeadlines' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Foundra.AuraProofMarket.reportWindowMatchesDeadlines

/-- info: 'Foundra.AuraProofMarket.sealedMarketRejectsReportsAndClosing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Foundra.AuraProofMarket.sealedMarketRejectsReportsAndClosing

/-- info: 'Foundra.AuraMoneyline.atPublishedOddsExactly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Foundra.AuraMoneyline.atPublishedOddsExactly

/-- info: 'Foundra.AuraOrderFill.matchHonorsBothOrders' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Foundra.AuraOrderFill.matchHonorsBothOrders

/-- info: 'Foundra.AuraOrderFill.matchRejectsOtherPrices' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Foundra.AuraOrderFill.matchRejectsOtherPrices

/-- info: 'Foundra.AuraAdmission.admissionPreservesRoster' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Foundra.AuraAdmission.admissionPreservesRoster
