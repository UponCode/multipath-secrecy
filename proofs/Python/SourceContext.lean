import Python.Records
import Python.Kept
set_option autoImplicit false

/-! Protocol of the source context manager, under the handle abstraction.
The external action of clearing pending data and closing the database is closeHandle.
The generator checks the four corresponding Python method bodies. -/
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py.SourceContext
variable [Stop]

def calls : Methods := fun f vs =>
  match vs with
  | [.obj (.ref r)] => if f = "Endpoint.close" then do
      closeHandle r
      pure .none
    else bad
  | _ => bad

def enter (g : Gens) (r : Ref) :=
  run calls g ["self"] [.ret (.name "self")] [enc r]

def leave (g : Gens) (r : Ref) (args : Val) :=
  run (fun f vs => if f = "Core.close" then
      run calls g ["self"] [.expr (.call "Endpoint.close" [.name "self"])] vs
    else bad) g ["self","_"] [.expr (.call "Core.close" [.name "self"])] [enc r,args]

theorem enter_eq (g : Gens) (r : Ref) : enter g r = pure (enc r) := by
  simp [enter,run,exec,execOne,evalE,lookupM,argsEnv]

theorem leave_eq (g : Gens) (r : Ref) (args : Val) :
    leave g r args = (do closeHandle r; pure .none) := by
  simp [leave,run,exec,execOne,evalE,evalL,lookupM,argsEnv,calls]

/-- The rule of the `with` statement, written by hand: on normal or exceptional return run the exit
method, then return or raise as the body did. Process death skips it. The value of the exit method
is dropped, where CPython suppresses the exception if it is true; `leave_eq` gives `None`. -/
def runBlock {α : Type} (g : Gens) (r : Ref) (normal error : Val) (body : Ref → M α) : M α :=
  fun e w =>
    match enter g r e w with
    | (.ok (.obj (.ref s)),e',w') =>
      match body s e' w' with
      | (.ok a,e'',w'') => (do let _ ← leave g s normal; pure a) e'' w''
      | (.raised,e'',w'') => (do let _ ← leave g s error; raise) e'' w''
      | (.died,e'',w'') => (.died,e'',w'')
    | (.died,e',w') => (.died,e',w')
    | (.raised,e',w') => (.raised,e',w')
    | (.ok _,e',w') => bad e' w'

theorem block_eq {α : Type} (g : Gens) (r : Ref) (normal error : Val) (body : Ref → M α) :
    runBlock g r normal error body = coreBlock r (body r) := by
  funext e w
  unfold runBlock coreBlock
  simp only [enter_eq, leave_eq, pure_run, enc_ref, bind_run, cleanup]
  generalize body r e w = z
  obtain ⟨x,_,_⟩ := z
  cases x <;> rfl

end Py.SourceContext
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
