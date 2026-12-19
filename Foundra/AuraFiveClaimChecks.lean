import Foundra.AuraFiveBoundary

/-! Supplemental checks for the public explanation. They do not change the
    program or the original 95-term proof export. -/
set_option warningAsError true
namespace Foundra.AuraFive.ClaimChecks
open LeanSVM
open AuraObserveMarket (rows resolve)
open AuraObserveMarket.Wire (input event Release)

/-- TTT NNY NYY. Six non-tie reports are confined to groups B and C. -/
def tieView : List UInt64 := [6,6,6,3,3,2,3,2,2]

theorem uniqueTieStillPending :
    Model.compatible tieView 2 = false ∧
    Model.compatible tieView 3 = false ∧
    Model.compatible tieView 6 = true ∧
    tieView.count 6 = 3 ∧ resolve tieView = 0 ∧
    Model.accepted tieView = false := by decide

/-- A supported release carrying these exact reports fails in the model. -/
theorem uniqueTieBlocksRelease {s : SvmState} {side : UInt64}
    (wire : Release s side) (view : rows s event = tieView) :
    entrypoint input s = .err Err.invalidAccountData s := by
  apply Settlement.rejectRelease wire
  rw [view]
  exact uniqueTieStillPending.2.2.2.2.2

/-- There is no four-vote requirement in the separate reserve decoder. -/
theorem sameReportsDifferentRules :
    Reserve.resolve ⟨[6,6,6], [3,3,2], [3,2,2], [0,0,0]⟩ = 6 ∧
    Model.accepted tieView = false := by decide

#print axioms uniqueTieStillPending
#print axioms uniqueTieBlocksRelease
#print axioms sameReportsDifferentRules
end Foundra.AuraFive.ClaimChecks
