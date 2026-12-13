import Init.Omega

set_option warningAsError true

namespace Foundra.AuraAdmission

inductive Access (Wallet : Type) where
  | openAccess
  | allowlist (wallets : List Wallet)

inductive Participation where
  | twoParty
  | multiparty (additionalSeats : Nat)

def Participation.capacity : Participation → Nat
  | .twoParty => 2
  | .multiparty additionalSeats => 3 + additionalSeats

structure Terms (Wallet : Type) where
  access : Access Wallet
  participation : Participation
  joinBefore : Nat

def Access.allows (access : Access Wallet) (wallet : Wallet) : Prop :=
  match access with
  | .openAccess => True
  | .allowlist wallets => wallet ∈ wallets

instance [DecidableEq Wallet] (access : Access Wallet) (wallet : Wallet) : Decidable (access.allows wallet) :=
  match access with
  | .openAccess => isTrue trivial
  | .allowlist wallets => inferInstanceAs (Decidable (wallet ∈ wallets))

/-- Admission for a wallet whose transaction signature has already been verified. -/
def admit [DecidableEq Wallet] (terms : Terms Wallet) (roster : List Wallet) (wallet : Wallet) (slot : Nat) :
    Option (List Wallet) :=
  if terms.access.allows wallet ∧ wallet ∉ roster ∧ roster.length < terms.participation.capacity ∧ slot < terms.joinBefore
  then some (wallet :: roster) else none

theorem admitsExactlyWhenEligible [DecidableEq Wallet] (terms : Terms Wallet) (roster : List Wallet)
    (wallet : Wallet) (slot : Nat) :
    admit terms roster wallet slot = some (wallet :: roster) ↔
      terms.access.allows wallet ∧ wallet ∉ roster ∧ roster.length < terms.participation.capacity ∧ slot < terms.joinBefore := by
  simp [admit, ite_eq_left_iff]

theorem admissionPreservesRoster [DecidableEq Wallet] (terms : Terms Wallet) (roster next : List Wallet)
    (wallet : Wallet) (slot : Nat) (accepted : admit terms roster wallet slot = some next)
    (unique : roster.Nodup) : next.Nodup ∧ next.length ≤ terms.participation.capacity := by
  unfold admit at accepted
  split at accepted
  · rename_i eligible
    obtain rfl := Option.some.inj accepted
    exact ⟨List.nodup_cons.mpr ⟨eligible.2.1, unique⟩, Nat.succ_le_of_lt eligible.2.2.1⟩
  · contradiction

theorem acceptedWalletCannotRejoin [DecidableEq Wallet] (terms : Terms Wallet) (roster : List Wallet)
    (wallet : Wallet) (slot : Nat) : admit terms (wallet :: roster) wallet slot = none := by
  simp [admit]

example : admit (⟨.openAccess, .twoParty, 30⟩ : Terms Nat) [1] 2 29 = some [2, 1] := by decide
example : admit (⟨.allowlist [2], .twoParty, 30⟩ : Terms Nat) [1] 3 29 = none := by decide
example : admit (⟨.openAccess, .multiparty 0, 30⟩ : Terms Nat) [1, 2] 3 29 = some [3, 1, 2] := by decide
example : admit (⟨.allowlist [3], .multiparty 0, 30⟩ : Terms Nat) [1, 2] 3 29 = some [3, 1, 2] := by decide
example : admit (⟨.openAccess, .twoParty, 30⟩ : Terms Nat) [1, 2] 3 29 = none := by decide
example : admit (⟨.openAccess, .twoParty, 30⟩ : Terms Nat) [1] 2 30 = none := by decide

end Foundra.AuraAdmission
