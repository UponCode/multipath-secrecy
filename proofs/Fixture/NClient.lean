import Fixture.NBase
set_option autoImplicit false

/-! The fixed client on a pair provisioned with session cap `n`. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
open Host.Execution
namespace Fixture

/-- The commands of the fixed client over `n` epochs: per epoch a reopen, six trips under the
names 8 to 13, a local release of 12 and 13, then a transition (offer, rotate, close) in every
epoch but the last and a revocation and two closes in the last. No command after `n` epochs. -/
def commandN (n : Nat) (xs : List (Option Shown)) : Option Command :=
  let i := xs.length
  let e := i / 23
  let j := i % 23
  let req : Loose Request := .val ⟨.val 1,.val 1,.val 2,.val (e : Int),.val ((21*e+j : Nat) : Int)⟩
  if n ≤ e then none
  else if j = 0 then some (.construct (.val 1))
  else if j ≤ 18 then
    match j % 3, xs.getLast? with
    | 1,_ => some (.start req)
    | 2,some (some (.frames [x,y])) => some (.receive req (.val [.val x,.val y]))
    | 0,some (some (.reply (some v))) => some (.finish req (.val v))
    | _,_ => none
  else if j = 19 then some (.release req (.val [.val 12,.val 13]))
  else if j = 20 then some (if e = n - 1 then .revoke else .offer req)
  else if j = 21 && e < n - 1 then
    match xs.getLast? with
    | some (some (.document ticket)) => some (.rotate req (.val ticket))
    | _ => none
  else some .close

/-- The fixed client of `n` epochs: it observes route `false` and always delivers. -/
def fixedN (n : Nat) : Dispatcher :=
  ⟨false,fun _ => .deliver,fun xs _ => (commandN n xs).map fun cmd => (cmd,env (xs.length+1))⟩

/-- The boot record of a pair provisioned with session cap `n`. -/
def bootN (n : Nat) : Boot := ⟨1,2,24,24,20,n,env 0⟩

/-- The policy of `n` epochs: a rotation while fewer than `n - 1` documents are published. -/
def specimenN (n : Nat) : Specimen 6 0 :=
  { specimen with rotate := fun x => decide (number x < n - 1) }

/-- The fixed client of `n` epochs as a host system. -/
def systemN (n : Nat) := installed (specimenN n) (bootN n) (fixedN n) slots

theorem systemN_four : systemN 4 = system := rfl
theorem fixedN_four : fixedN 4 = fixed := rfl
theorem bootN_four : bootN 4 = boot := rfl

end Fixture
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
