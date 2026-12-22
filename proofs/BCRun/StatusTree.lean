import BCRun.Prims

set_option autoImplicit false

/-! The source tree of `Core.status` in pieces with names. `status_tree` compares them with the captured tree. -/
namespace BCRun
open PyBC
open PyBC.Gen

def status_missing : Expr :=
  (.boolop false (.cons (.compare (.name n!"reserved") [.lt] (.cons (.call (.name n!"min") (.cons (.name n!"width") (.cons (.name n!"starts") .nil)) [] .nil) .nil)) (.cons (.not (.attr (.name n!"ep") n!"pending")) (.cons (.not (.name n!"pending")) (.cons (.not (.attr (.name n!"ep") n!"closed")) .nil)))))
def status_state : Expr :=
  (.ifExp (.attr (.name n!"ep") n!"abandoned") (.const (.str n!"retired")) (.ifExp (.attr (.name n!"ep") n!"closed") (.const (.str n!"closed")) (.ifExp (.attr (.name n!"ep") n!"locked") (.const (.str n!"waiting_receipt")) (.ifExp (.compare (.name n!"phase") [.eq] (.cons (.const (.int 2)) .nil)) (.const (.str n!"waiting_activation")) (.ifExp (.compare (.name n!"phase") [.eq] (.cons (.const (.int 1)) .nil)) (.const (.str n!"frozen")) (.ifExp (.boolop true (.cons (.attr (.name n!"ep") n!"pending") (.cons (.name n!"pending") .nil))) (.const (.str n!"pending")) (.const (.str n!"open"))))))))
def status_available : Expr :=
  (.boolop false (.cons (.compare (.attr (.name n!"ep") n!"role") [.eq] (.cons (.const (.str n!"alice")) .nil)) (.cons (.compare (.name n!"state") [.eq] (.cons (.const (.str n!"open")) .nil)) (.cons (.not (.name n!"missing")) .nil))))
def status_issue : Expr :=
  (.boolop false (.cons (.name n!"available") (.cons (.not (.call (.attr (.name n!"self") n!"_transition") .nil [] .nil)) (.cons (.not (.attr (.name n!"ep") n!"stream")) .nil))))
def status_rotate : Expr :=
  (.boolop false (.cons (.name n!"available") (.cons (.boolop true (.cons (.compare (.attr (.name n!"ep") n!"session_cap") [.is] (.cons (.const .none) .nil)) (.cons (.call (.attr (.name n!"self") n!"_transition") .nil [] .nil) .nil))) .nil)))
def status_held : Expr :=
  (.ifExp (.compare (.attr (.name n!"ep") n!"rotation_starts") [.isNot] (.cons (.const .none) .nil)) (.const (.int 3)) (.const (.int 0)))
def status_profile : Expr :=
  (.attr (.attr (.name n!"ep") n!"profile") n!"name")
def status_role : Expr :=
  (.attr (.name n!"ep") n!"role")
def status_session : Expr :=
  (.call (.attr (.attr (.name n!"ep") n!"session") n!"hex") .nil [] .nil)
def status_generation : Expr :=
  (.attr (.name n!"ep") n!"depth")
def status_rotation_first : Expr :=
  (.compare (.attr (.name n!"ep") n!"rotation_starts") [.isNot] (.cons (.const .none) .nil))
def status_session_cap : Expr :=
  (.attr (.name n!"ep") n!"session_cap")
def status_control_only : Expr :=
  (.boolop false (.cons (.call (.attr (.name n!"self") n!"_transition") .nil [] .nil) (.cons (.not (.attr (.name n!"ep") n!"stream")) .nil)))
def status_stream : Expr :=
  (.attr (.name n!"ep") n!"stream")
def status_local_keys : Expr :=
  (.ifExp (.boolop false (.cons (.name n!"available") (.cons (.attr (.name n!"ep") n!"stream") .nil))) (.binop .mult (.name n!"WIDTH") (.call (.name n!"min") (.cons (.name n!"GRANT_NAMES") (.cons (.name n!"application") .nil)) [] .nil)) (.const (.int 0)))
def status_remaining_rotations : Expr :=
  (.ifExp (.compare (.attr (.name n!"ep") n!"session_cap") [.is] (.cons (.const .none) .nil)) (.const .none) (.binop .sub (.binop .sub (.attr (.name n!"ep") n!"session_cap") (.attr (.name n!"ep") n!"depth")) (.const (.int 1))))
def status_remaining_checks : Expr :=
  (.ifExp (.compare (.attr (.name n!"ep") n!"role") [.eq] (.cons (.const (.str n!"bob")) .nil)) (.name n!"checks") (.const .none))
def status_remaining_answers : Expr :=
  (.ifExp (.compare (.attr (.name n!"ep") n!"role") [.eq] (.cons (.const (.str n!"alice")) .nil)) (.name n!"answers") (.const .none))
def status_next_batch_keys : Expr :=
  (.ifExp (.name n!"can_issue") (.binop .mult (.name n!"WIDTH") (.call (.name n!"min") (.cons (.name n!"GRANT_NAMES") (.cons (.call (.name n!"max") (.cons (.const (.int 0)) (.cons (.binop .sub (.binop .sub (.name n!"blocks") (.name n!"held")) (.const (.int 1))) .nil)) [] .nil) .nil)) [] .nil)) (.const (.int 0)))
def status_can_offer_rotation : Expr :=
  (.boolop false (.cons (.name n!"can_rotate") (.cons (.compare (.name n!"blocks") [.ge] (.cons (.name n!"ROTATION_BLOCKS") .nil)) .nil)))

/-- The statements under `with ep._step():`. -/
def status_block : Stmts :=
  (.cons (.assign (.cons (.name n!"blocks") .nil) (.call (.attr (.name n!"ep") n!"inventory") .nil [] .nil))
  (.cons (.assign (.cons (.tuple (.cons (.name n!"pending") (.cons (.name n!"phase") (.cons (.name n!"application") .nil)))) .nil) (.tuple (.cons (.const .none) (.cons (.const (.int 0)) (.cons (.const (.int 0)) .nil)))))
  (.cons (.ite (.attr (.name n!"ep") n!"stream") (.cons (.assign (.cons (.name n!"options") .nil) (.call (.name n!"dict") (.cons (.call (.attr (.attr (.name n!"ep") n!"db") n!"execute") (.cons (.const (.str n!"SELECT name, value FROM options")) .nil) [] .nil) .nil) [] .nil)) (.cons (.assign (.cons (.name n!"phase") .nil) (.subscript (.name n!"options") (.const (.str n!"stream_phase")))) (.cons (.ite (.subscript (.name n!"options") (.const (.str n!"outstanding"))) (.cons (.assign (.cons (.name n!"pending") .nil) (.call (.name n!"StreamPosition") (.cons (.attr (.name n!"ep") n!"session") (.cons (.attr (.name n!"ep") n!"depth") (.cons (.subscript (.name n!"options") (.const (.str n!"outstanding"))) .nil))) [] .nil)) .nil) .nil) (.cons (.assign (.cons (.tuple (.cons (.name n!"application") .nil)) .nil) (.call (.attr (.call (.attr (.attr (.name n!"ep") n!"db") n!"execute") (.cons (.const (.str n!"SELECT count(*) FROM chunks WHERE name>=12")) .nil) [] .nil) n!"fetchone") .nil [] .nil)) .nil)))) .nil)
  (.cons (.assign (.cons (.name n!"starts_left") .nil) (.const .none))
  (.cons (.assign (.cons (.name n!"missing") .nil) (.const (.bool false)))
  (.cons (.ite (.boolop false (.cons (.compare (.attr (.name n!"ep") n!"rotation_starts") [.isNot] (.cons (.const .none) .nil)) (.cons (.compare (.attr (.name n!"ep") n!"role") [.eq] (.cons (.const (.str n!"alice")) .nil)) .nil))) (.cons (.assign (.cons (.tuple (.cons (.name n!"starts") .nil)) .nil) (.call (.attr (.call (.attr (.attr (.name n!"ep") n!"db") n!"execute") (.cons (.const (.str n!"SELECT value FROM options WHERE name='starts'")) .nil) [] .nil) n!"fetchone") .nil [] .nil)) (.cons (.assign (.cons (.name n!"starts_left") .nil) (.binop .sub (.attr (.name n!"ep") n!"rotation_starts") (.name n!"starts"))) (.cons (.assign (.cons (.name n!"width") .nil) (.ifExp (.boolop true (.cons (.attr (.name n!"ep") n!"stream") (.cons (.call (.attr (.name n!"self") n!"_transition") .nil [] .nil) .nil))) (.const (.int 4)) (.const (.int 3)))) (.cons (.assign (.cons (.tuple (.cons (.name n!"reserved") .nil)) .nil) (.call (.attr (.call (.attr (.attr (.name n!"ep") n!"db") n!"execute") (.cons (.const (.str n!"SELECT count(*) FROM chunks WHERE name BETWEEN 8 AND ?")) (.cons (.tuple (.cons (.binop .add (.const (.int 7)) (.name n!"width")) .nil)) .nil)) [] .nil) n!"fetchone") .nil [] .nil)) (.cons (.assign (.cons (.name n!"missing") .nil) status_missing) .nil))))) .nil)
  (.cons (.assign (.cons (.tuple (.cons (.name n!"masks") .nil)) .nil) (.call (.attr (.call (.attr (.attr (.name n!"ep") n!"db") n!"execute") (.cons (.const (.str n!"SELECT count(*) FROM masks WHERE name < ?")) (.cons (.tuple (.cons (.name n!"PARENT_LIMIT") .nil)) .nil)) [] .nil) n!"fetchone") .nil [] .nil))
  (.cons (.assign (.cons (.tuple (.cons (.name n!"checks") (.cons (.name n!"answers") .nil))) .nil) (.call (.attr (.call (.attr (.attr (.name n!"ep") n!"db") n!"execute") (.cons (.const (.str n!"SELECT max_checks-checks, max_answers-answers FROM limits WHERE id=1")) .nil) [] .nil) n!"fetchone") .nil [] .nil))
  (.cons (.assign (.cons (.tuple (.cons (.name n!"released") .nil)) .nil) (.call (.attr (.call (.attr (.attr (.name n!"ep") n!"db") n!"execute") (.cons (.const (.str n!"SELECT value FROM options WHERE name='released'")) .nil) [] .nil) n!"fetchone") .nil [] .nil))
  .nil)))))))))

/-- The statements behind it. -/
def status_tail : Stmts :=
  (.cons (.assign (.cons (.name n!"state") .nil) status_state)
  (.cons (.assign (.cons (.name n!"available") .nil) status_available)
  (.cons (.assign (.cons (.name n!"can_issue") .nil) status_issue)
  (.cons (.assign (.cons (.name n!"can_rotate") .nil) status_rotate)
  (.cons (.assign (.cons (.name n!"held") .nil) status_held)
  (.cons (.ret (.dict (.cons (.const (.str n!"profile")) (.cons status_profile (.cons (.const (.str n!"role")) (.cons status_role (.cons (.const (.str n!"state")) (.cons (.name n!"state") (.cons (.const (.str n!"session")) (.cons status_session (.cons (.const (.str n!"generation")) (.cons status_generation (.cons (.const (.str n!"rotation_first")) (.cons status_rotation_first (.cons (.const (.str n!"session_cap")) (.cons status_session_cap (.cons (.const (.str n!"control_only")) (.cons status_control_only (.cons (.const (.str n!"stream")) (.cons status_stream (.cons (.const (.str n!"outstanding")) (.cons (.name n!"pending") (.cons (.const (.str n!"application_blocks")) (.cons (.name n!"application") (.cons (.const (.str n!"local_keys")) (.cons status_local_keys (.cons (.const (.str n!"remaining_rotations")) (.cons status_remaining_rotations (.cons (.const (.str n!"remaining_starts")) (.cons (.name n!"starts_left") (.cons (.const (.str n!"prefix_failed")) (.cons (.name n!"missing") (.cons (.const (.str n!"whole_blocks")) (.cons (.name n!"blocks") (.cons (.const (.str n!"mask_count")) (.cons (.name n!"masks") (.cons (.const (.str n!"released_keys")) (.cons (.name n!"released") (.cons (.const (.str n!"remaining_checks")) (.cons status_remaining_checks (.cons (.const (.str n!"remaining_answers")) (.cons status_remaining_answers (.cons (.const (.str n!"next_batch_keys")) (.cons status_next_batch_keys (.cons (.const (.str n!"can_offer_rotation")) (.cons status_can_offer_rotation .nil))))))))))))))))))))))))))))))))))))))))))))))
  .nil))))))

theorem status_tree : Core_status_body =
    (.cons (.expr (.const (.str n!"Local capacity only. This cannot establish peer state or path independence.")))
    (.cons (.assign (.cons (.name n!"ep") .nil) (.attr (.name n!"self") n!"_ep"))
    (.cons (.with_ (.cons (.call (.attr (.name n!"ep") n!"_step") .nil [] .nil) .absent .nil) status_block) status_tail))) := rfl

end BCRun
