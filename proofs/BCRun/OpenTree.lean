import BCRun.Raw.epOpenReload
import BCRun.Loads
import BCRun.Raw.writeAnchor
import BCRun.Raw.sweep

set_option autoImplicit false

/-! `Endpoint.__init__`: its statements in seven lists, so that each one can be treated in a theorem of its own. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen

/-- The last statements of the transaction: the anchor, the new mark and the new generation. -/
def epOpen_t6 : Stmts :=
  (.cons (.ite (.compare (.attr (.name n!"self") n!"anchor") [.isNot] (.cons (.const .none) .nil))
     (.cons (.ite (.boolop true (.cons (.compare (.call (.name n!"type") (.cons (.name n!"minimum") .nil) [] .nil) [.isNot] (.cons (.name n!"int") .nil)) (.cons (.compare (.name n!"minimum") [.lt] (.cons (.const (.int 0)) .nil)) (.cons (.compare (.call (.name n!"type") (.cons (.subscript (.name n!"options") (.const (.str n!"mark"))) .nil) [] .nil) [.isNot] (.cons (.name n!"int") .nil)) (.cons (.not (.call (.name n!"at_least") (.cons (.subscript (.name n!"options") (.const (.str n!"mark"))) (.cons (.name n!"minimum") .nil)) [] .nil)) .nil)))))
      (.cons (.raise (.call (.name n!"PermissionError") (.cons (.const (.str n!"device mark predates controller checkpoint")) .nil) [] .nil) .absent)
      .nil)
      .nil)
     (.cons (.assign (.cons (.name n!"anchored") .nil) (.call (.attr (.name n!"self") n!"_anchored") .nil [] .nil))
     (.cons (.ite (.boolop false (.cons (.attr (.name n!"self") n!"stream") (.cons (.compare (.name n!"anchored") [.ne] (.cons (.subscript (.name n!"options") (.const (.str n!"mark"))) .nil)) .nil)))
      (.cons (.raise (.call (.name n!"RuntimeError") (.cons (.const (.str n!"stream store and external mark differ")) .nil) [] .nil) .absent)
      .nil)
      .nil)
     (.cons (.ite (.compare (.name n!"anchored") [.gt] (.cons (.subscript (.name n!"options") (.const (.str n!"mark"))) .nil))
      (.cons (.raise (.call (.name n!"RuntimeError") (.cons (.const (.str n!"store is older than its anchor: a restored copy is refused, provision a fresh session")) .nil) [] .nil) .absent)
      .nil)
      .nil)
     (.cons (.assign (.cons (.attr (.name n!"self") n!"mark") .nil) (.binop .add (.subscript (.name n!"options") (.const (.str n!"mark"))) (.const (.int 1))))
     (.cons (.expr (.call (.attr (.attr (.name n!"self") n!"db") n!"execute") (.cons (.const (.str n!"UPDATE options SET value=? WHERE name='mark'")) (.cons (.tuple (.cons (.attr (.name n!"self") n!"mark") .nil)) .nil)) [] .nil))
     .nil))))))
     .nil)
  (.cons (.expr (.call (.attr (.attr (.name n!"self") n!"db") n!"execute") (.cons (.const (.str n!"UPDATE config SET generation=? WHERE id=1")) (.cons (.tuple (.cons (.attr (.name n!"self") n!"generation") .nil)) .nil)) [] .nil))
  .nil))
/-- `if self.managed and self.role == "alice":` -/
def epOpen_t5 : Stmts :=
  (.cons (.ite (.boolop false (.cons (.attr (.name n!"self") n!"managed") (.cons (.compare (.attr (.name n!"self") n!"role") [.eq] (.cons (.const (.str n!"alice")) .nil)) .nil))) epOpen_reload .nil)
  epOpen_t6)
/-- From `self.strict` to the two tests of `options["anchor"]`. -/
def epOpen_t4 : Stmts :=
  (.cons (.assign (.cons (.attr (.name n!"self") n!"strict") .nil) (.call (.name n!"bool") (.cons (.call (.attr (.name n!"options") n!"get") (.cons (.const (.str n!"strict")) (.cons (.const (.int 0)) .nil)) [] .nil) .nil) [] .nil))
  (.cons (.assign (.cons (.attr (.name n!"self") n!"status") .nil) (.call (.name n!"bool") (.cons (.call (.attr (.name n!"options") n!"get") (.cons (.const (.str n!"status")) (.cons (.const (.int 1)) .nil)) [] .nil) .nil) [] .nil))
  (.cons (.assign (.cons (.attr (.name n!"self") n!"closed") .nil) (.call (.name n!"bool") (.cons (.call (.attr (.name n!"options") n!"get") (.cons (.const (.str n!"closed")) (.cons (.const (.int 0)) .nil)) [] .nil) .nil) [] .nil))
  (.cons (.assign (.cons (.attr (.name n!"self") n!"locked") .nil) (.call (.name n!"bool") (.cons (.call (.attr (.name n!"options") n!"get") (.cons (.const (.str n!"locked")) (.cons (.const (.int 0)) .nil)) [] .nil) .nil) [] .nil))
  (.cons (.assign (.cons (.attr (.name n!"self") n!"abandoned") .nil) (.call (.name n!"bool") (.cons (.call (.attr (.name n!"options") n!"get") (.cons (.const (.str n!"abandoned")) (.cons (.const (.int 0)) .nil)) [] .nil) .nil) [] .nil))
  (.cons (.assign (.cons (.attr (.name n!"self") n!"control") .nil) (.call (.attr (.name n!"options") n!"get") (.cons (.const (.str n!"control")) (.cons (.const (.int 0)) .nil)) [] .nil))
  (.cons (.assign (.cons (.attr (.name n!"self") n!"depth") .nil) (.call (.attr (.name n!"options") n!"get") (.cons (.const (.str n!"depth")) (.cons (.const (.int 0)) .nil)) [] .nil))
  (.cons (.assign (.cons (.tuple (.cons (.attr (.name n!"self") n!"loaded") .nil)) .nil) (.call (.attr (.call (.attr (.attr (.name n!"self") n!"db") n!"execute") (.cons (.const (.str n!"SELECT count(*) FROM chunks WHERE name >= ?")) (.cons (.tuple (.cons (.name n!"PARENT_LIMIT") .nil)) .nil)) [] .nil) n!"fetchone") .nil [] .nil))
  (.cons (.ite (.boolop false (.cons (.call (.attr (.name n!"options") n!"get") (.cons (.const (.str n!"anchor")) (.cons (.const (.int 0)) .nil)) [] .nil) (.cons (.compare (.attr (.name n!"self") n!"anchor") [.is] (.cons (.const .none) .nil)) .nil)))
     (.cons (.raise (.call (.name n!"RuntimeError") (.cons (.const (.str n!"this store was provisioned with an anchor and opens only together with it")) .nil) [] .nil) .absent)
     .nil)
     .nil)
  (.cons (.ite (.boolop false (.cons (.compare (.attr (.name n!"self") n!"anchor") [.isNot] (.cons (.const .none) .nil)) (.cons (.not (.call (.attr (.name n!"options") n!"get") (.cons (.const (.str n!"anchor")) (.cons (.const (.int 0)) .nil)) [] .nil)) .nil)))
     (.cons (.raise (.call (.name n!"RuntimeError") (.cons (.const (.str n!"this store was provisioned without an anchor")) .nil) [] .nil) .absent)
     .nil)
     .nil)
  epOpen_t5))))))))))
/-- The tests of the ledgers. -/
def epOpen_t3 : Stmts :=
  (.cons (.ite (.compare (.name n!"mode") [.isIn] (.cons (.tuple (.cons (.const (.int 3)) (.cons (.const (.int 4)) .nil))) .nil))
     (.cons (.ite (.boolop true (.cons (.compare (.call (.name n!"type") (.cons (.attr (.name n!"self") n!"session_cap") .nil) [] .nil) [.isNot] (.cons (.name n!"int") .nil)) (.cons (.compare (.call (.name n!"type") (.cons (.call (.attr (.name n!"options") n!"get") (.cons (.const (.str n!"depth")) .nil) [] .nil) .nil) [] .nil) [.isNot] (.cons (.name n!"int") .nil)) (.cons (.not (.compare (.const (.int 0)) [.le, .lt, .lt] (.cons (.subscript (.name n!"options") (.const (.str n!"depth"))) (.cons (.attr (.name n!"self") n!"session_cap") (.cons (.binop .pow (.const (.int 2)) (.const (.int 63))) .nil))))) (.cons (.compare (.call (.name n!"type") (.cons (.call (.attr (.name n!"options") n!"get") (.cons (.const (.str n!"last_accepted")) .nil) [] .nil) .nil) [] .nil) [.isNot] (.cons (.name n!"int") .nil)) (.cons (.not (.compare (.const (.int 0)) [.le, .lt] (.cons (.subscript (.name n!"options") (.const (.str n!"last_accepted"))) (.cons (.name n!"PARENT_LIMIT") .nil)))) .nil))))))
      (.cons (.raise (.call (.name n!"ValueError") (.cons (.const (.str n!"invalid chain ledger")) .nil) [] .nil) .absent)
      .nil)
      .nil)
     .nil)
     (.cons (.ite (.boolop true (.cons (.compare (.attr (.name n!"self") n!"session_cap") [.isNot] (.cons (.const .none) .nil)) (.cons (.compare (.const (.str n!"last_accepted")) [.isIn] (.cons (.name n!"options") .nil)) .nil)))
      (.cons (.raise (.call (.name n!"ValueError") (.cons (.const (.str n!"inconsistent chain marker")) .nil) [] .nil) .absent)
      .nil)
      .nil)
     .nil))
  (.cons (.ite (.attr (.name n!"self") n!"stream")
     (.cons (.assign (.cons (.tuple (.cons (.name n!"phase") (.cons (.name n!"pending") .nil))) .nil) (.tuple (.cons (.call (.attr (.name n!"options") n!"get") (.cons (.const (.str n!"stream_phase")) .nil) [] .nil) (.cons (.call (.attr (.name n!"options") n!"get") (.cons (.const (.str n!"outstanding")) .nil) [] .nil) .nil))))
     (.cons (.assign (.cons (.name n!"label") .nil) (.call (.attr (.name n!"int") n!"from_bytes") (.cons (.attr (.name n!"self") n!"session") (.cons (.const (.str n!"big")) .nil)) [] .nil))
     (.cons (.ite (.boolop true (.cons (.compare (.call (.name n!"type") (.cons (.name n!"phase") .nil) [] .nil) [.isNot] (.cons (.name n!"int") .nil)) (.cons (.compare (.name n!"phase") [.notIn] (.cons (.tuple (.cons (.const (.int 0)) (.cons (.const (.int 1)) (.cons (.const (.int 2)) .nil)))) .nil)) (.cons (.boolop false (.cons (.compare (.attr (.name n!"self") n!"role") [.eq] (.cons (.const (.str n!"alice")) .nil)) (.cons (.compare (.name n!"phase") [.ne] (.cons (.const (.int 0)) .nil)) .nil))) (.cons (.boolop false (.cons (.compare (.name n!"phase") [.eq] (.cons (.const (.int 2)) .nil)) (.cons (.not (.subscript (.name n!"options") (.const (.str n!"depth")))) .nil))) (.cons (.compare (.call (.name n!"type") (.cons (.name n!"pending") .nil) [] .nil) [.isNot] (.cons (.name n!"int") .nil)) (.cons (.not (.boolop true (.cons (.compare (.name n!"pending") [.eq] (.cons (.const (.int 0)) .nil)) (.cons (.boolop false (.cons (.compare (.attr (.name n!"self") n!"role") [.eq] (.cons (.const (.str n!"alice")) .nil)) (.cons (.compare (.name n!"FIRST_ROOT") [.le, .lt] (.cons (.name n!"pending") (.cons (.name n!"PARENT_LIMIT") .nil))) .nil))) .nil)))) (.cons (.not (.compare (.subscript (.name n!"options") (.const (.str n!"depth"))) [.lt] (.cons (.name n!"label") .nil))) (.cons (.compare (.binop .sub (.binop .add (.name n!"label") (.attr (.name n!"self") n!"session_cap")) (.subscript (.name n!"options") (.const (.str n!"depth")))) [.gt] (.cons (.binop .pow (.const (.int 2)) (.const (.int 64))) .nil)) .nil)))))))))
      (.cons (.raise (.call (.name n!"ValueError") (.cons (.const (.str n!"invalid stream ledger")) .nil) [] .nil) .absent)
      .nil)
      .nil)
     .nil)))
     (.cons (.ite (.boolop true (.cons (.compare (.const (.str n!"stream_phase")) [.isIn] (.cons (.name n!"options") .nil)) (.cons (.compare (.const (.str n!"outstanding")) [.isIn] (.cons (.name n!"options") .nil)) .nil)))
      (.cons (.raise (.call (.name n!"ValueError") (.cons (.const (.str n!"inconsistent stream marker")) .nil) [] .nil) .absent)
      .nil)
      .nil)
     .nil))
  (.cons (.ite (.compare (.name n!"mode") [.isIn] (.cons (.tuple (.cons (.const (.int 2)) (.cons (.const (.int 3)) (.cons (.const (.int 4)) .nil)))) .nil))
     (.cons (.ite (.boolop true (.cons (.compare (.call (.name n!"type") (.cons (.attr (.name n!"self") n!"rotation_starts") .nil) [] .nil) [.isNot] (.cons (.name n!"int") .nil)) (.cons (.not (.compare (.const (.int 4)) [.le, .lt] (.cons (.attr (.name n!"self") n!"rotation_starts") (.cons (.binop .pow (.const (.int 2)) (.const (.int 63))) .nil)))) (.cons (.compare (.call (.name n!"type") (.cons (.call (.attr (.name n!"options") n!"get") (.cons (.const (.str n!"starts")) .nil) [] .nil) .nil) [] .nil) [.isNot] (.cons (.name n!"int") .nil)) (.cons (.not (.compare (.const (.int 0)) [.le, .le] (.cons (.subscript (.name n!"options") (.const (.str n!"starts"))) (.cons (.attr (.name n!"self") n!"rotation_starts") .nil)))) .nil)))))
      (.cons (.raise (.call (.name n!"ValueError") (.cons (.const (.str n!"invalid rotation start ledger")) .nil) [] .nil) .absent)
      .nil)
      .nil)
     .nil)
     (.cons (.ite (.boolop true (.cons (.compare (.attr (.name n!"self") n!"rotation_starts") [.isNot] (.cons (.const .none) .nil)) (.cons (.compare (.const (.str n!"starts")) [.isIn] (.cons (.name n!"options") .nil)) .nil)))
      (.cons (.raise (.call (.name n!"ValueError") (.cons (.const (.str n!"inconsistent batch marker")) .nil) [] .nil) .absent)
      .nil)
      .nil)
     .nil))
  (.cons (.ite (.compare (.name n!"mode") [.notIn] (.cons (.ifExp (.attr (.name n!"self") n!"_batch_only") (.tuple (.cons (.const (.int 1)) (.cons (.const (.int 2)) (.cons (.const (.int 3)) (.cons (.const (.int 4)) .nil))))) (.tuple (.cons (.const (.int 0)) .nil))) .nil))
     (.cons (.raise (.call (.name n!"ValueError") (.cons (.const (.str n!"incompatible store interface")) .nil) [] .nil) .absent)
     .nil)
     .nil)
  epOpen_t4))))
/-- From `tables` to `self.anchor_id`. -/
def epOpen_t2 : Stmts :=
  (.cons (.assign (.cons (.name n!"tables") .nil) (.comp .set (.name n!"name") (.cons (.tuple (.cons (.name n!"name") .nil)) (.call (.attr (.attr (.name n!"self") n!"db") n!"execute") (.cons (.const (.str n!"SELECT name FROM sqlite_master WHERE type='table'")) .nil) [] .nil) .nil .nil)))
  (.cons (.assign (.cons (.attr (.name n!"self") n!"limited") .nil) (.compare (.const (.str n!"limits")) [.isIn] (.cons (.name n!"tables") .nil)))
  (.cons (.assign (.cons (.name n!"options") .nil) (.ifExp (.compare (.const (.str n!"options")) [.isIn] (.cons (.name n!"tables") .nil)) (.call (.name n!"dict") (.cons (.call (.attr (.attr (.name n!"self") n!"db") n!"execute") (.cons (.const (.str n!"SELECT name, value FROM options")) .nil) [] .nil) .nil) [] .nil) (.dict .nil)))
  (.cons (.assign (.cons (.name n!"mode") .nil) (.call (.attr (.name n!"options") n!"get") (.cons (.const (.str n!"whole_batches")) (.cons (.const (.int 0)) .nil)) [] .nil))
  (.cons (.assign (.cons (.attr (.name n!"self") n!"rotation_starts") .nil) (.call (.attr (.name n!"options") n!"get") (.cons (.const (.str n!"max_starts")) .nil) [] .nil))
  (.cons (.assign (.cons (.attr (.name n!"self") n!"session_cap") .nil) (.call (.attr (.name n!"options") n!"get") (.cons (.const (.str n!"session_cap")) .nil) [] .nil))
  (.cons (.assign (.cons (.attr (.name n!"self") n!"stream") .nil) (.compare (.name n!"mode") [.eq] (.cons (.const (.int 4)) .nil)))
  (.cons (.assign (.cons (.attr (.name n!"self") n!"managed") .nil) (.boolop false (.cons (.attr (.name n!"self") n!"stream") (.cons (.compare (.const (.str n!"recovery")) [.isIn] (.cons (.name n!"tables") .nil)) .nil))))
  (.cons (.assign (.cons (.attr (.name n!"self") n!"anchor_id") .nil) (.ifExp (.boolop false (.cons (.attr (.name n!"self") n!"stream") (.cons (.compare (.const (.str n!"stream_identity")) [.isIn] (.cons (.name n!"tables") .nil)) .nil))) (.call (.name n!"_anchor_id") (.cons (.attr (.name n!"self") n!"db") .nil) [] .nil) (.const .none)))
  epOpen_t3)))))))))
/-- The row of `config`, from its query to `self.session`. -/
def epOpen_t1 : Stmts :=
  (.cons (.assign (.cons (.name n!"row") .nil) (.call (.attr (.call (.attr (.attr (.name n!"self") n!"db") n!"execute") (.cons (.const (.str n!"SELECT profile, role, generation, round_key, data_key, direction, session FROM config WHERE id=1")) .nil) [] .nil) n!"fetchone") .nil [] .nil))
  (.cons (.assign (.cons (.name n!"profile") .nil) (.ifExp (.compare (.name n!"row") [.is] (.cons (.const .none) .nil)) (.const .none) (.call (.attr (.name n!"PROFILES") n!"get") (.cons (.subscript (.name n!"row") (.const (.int 0))) .nil) [] .nil)))
  (.cons (.ite (.boolop true (.cons (.compare (.name n!"profile") [.is] (.cons (.const .none) .nil)) (.cons (.compare (.subscript (.name n!"row") (.const (.int 1))) [.notIn] (.cons (.tuple (.cons (.const (.str n!"alice")) (.cons (.const (.str n!"bob")) .nil))) .nil)) (.cons (.compare (.call (.name n!"len") (.cons (.subscript (.name n!"row") (.const (.int 3))) .nil) [] .nil) [.ne] (.cons (.attr (.name n!"profile") n!"round_key") .nil)) (.cons (.compare (.call (.name n!"len") (.cons (.subscript (.name n!"row") (.const (.int 4))) .nil) [] .nil) [.ne] (.cons (.attr (.name n!"profile") n!"data_key") .nil)) (.cons (.compare (.subscript (.name n!"row") (.const (.int 5))) [.notIn] (.cons (.tuple (.cons (.const (.str n!"parity")) (.cons (.const (.str n!"alice-to-bob")) .nil))) .nil)) .nil))))))
     (.cons (.raise (.call (.name n!"ValueError") (.cons (.const (.str n!"unsupported endpoint store")) .nil) [] .nil) .absent)
     .nil)
     .nil)
  (.cons (.assign (.cons (.attr (.name n!"self") n!"profile") .nil) (.name n!"profile"))
  (.cons (.assign (.cons (.attr (.name n!"self") n!"role") .nil) (.subscript (.name n!"row") (.const (.int 1))))
  (.cons (.assign (.cons (.attr (.name n!"self") n!"generation") .nil) (.binop .add (.subscript (.name n!"row") (.const (.int 2))) (.const (.int 1))))
  (.cons (.ite (.attr (.name n!"profile") n!"toeplitz")
     (.cons (.assign (.cons (.attr (.name n!"self") n!"round_hash") .nil) (.call (.name n!"ToeplitzHash") (.cons (.subscript (.name n!"row") (.const (.int 3))) (.cons (.attr (.name n!"profile") n!"raw") (.cons (.attr (.name n!"profile") n!"tag") .nil))) [] .nil))
     (.cons (.assign (.cons (.attr (.name n!"self") n!"data_hash") .nil) (.call (.name n!"ToeplitzHash") (.cons (.subscript (.name n!"row") (.const (.int 4))) (.cons (.attr (.name n!"profile") n!"block") (.cons (.attr (.name n!"profile") n!"tag") .nil))) [] .nil))
     .nil))
     (.cons (.assign (.cons (.attr (.name n!"self") n!"round_hash") .nil) (.call (.name n!"MatrixHash") (.cons (.subscript (.name n!"row") (.const (.int 3))) (.cons (.attr (.name n!"profile") n!"raw") .nil)) [] .nil))
     (.cons (.assign (.cons (.attr (.name n!"self") n!"data_hash") .nil) (.call (.name n!"MatrixHash") (.cons (.subscript (.name n!"row") (.const (.int 4))) (.cons (.attr (.name n!"profile") n!"block") .nil)) [] .nil))
     .nil)))
  (.cons (.assign (.cons (.attr (.name n!"self") n!"direction") .nil) (.subscript (.name n!"row") (.const (.int 5))))
  (.cons (.assign (.cons (.attr (.name n!"self") n!"session") .nil) (.subscript (.name n!"row") (.const (.int 6))))
  epOpen_t2)))))))))
/-- Behind the transaction. -/
def epOpen_last : Stmts :=
  (.cons (.ite (.compare (.attr (.name n!"self") n!"mark") [.isNot] (.cons (.const .none) .nil))
    (.cons (.expr (.call (.attr (.name n!"self") n!"_write_anchor") .nil [] .nil))
    .nil)
    .nil)
  (.cons (.expr (.call (.attr (.name n!"self") n!"_sweep") .nil [] .nil))
  .nil))
/-- The body of `try`. -/
def epOpen_try : Stmts :=
  (.cons (.expr (.call (.attr (.attr (.name n!"self") n!"db") n!"execute") (.cons (.const (.str n!"PRAGMA synchronous=FULL")) .nil) [] .nil))
  (.cons (.expr (.call (.attr (.attr (.name n!"self") n!"db") n!"execute") (.cons (.const (.str n!"PRAGMA secure_delete=ON")) .nil) [] .nil))
  (.cons (.with_ (.cons (.call (.name n!"transaction") (.cons (.attr (.name n!"self") n!"db") .nil) [] .nil) .absent .nil) epOpen_t1)
  epOpen_last)))
/-- The handler `except BaseException: self.db.close(); raise`. -/
def epOpen_handler : Handlers := (.cons (.name n!"BaseException") none
   (.cons (.expr (.call (.attr (.attr (.name n!"self") n!"db") n!"close") .nil [] .nil))
   (.cons (.raise .absent .absent)
   .nil)) .nil)

/-- The whole body. -/
theorem epOpen_body : Endpoint_open_body =
  .cons (.assign (.cons (.attr (.name n!"self") n!"db") .nil) (.call (.attr (.name n!"sqlite3") n!"connect") (.cons (.binop .add (.call (.attr (.call (.attr (.call (.name n!"Path") (.cons (.name n!"path") .nil) [] .nil) n!"resolve") .nil [] .nil) n!"as_uri") .nil [] .nil) (.const (.str n!"?mode=rw"))) .nil) [n!"uri", n!"isolation_level"] (.cons (.const (.bool true)) (.cons (.const .none) .nil)))) (
  .cons (.assign (.cons (.attr (.name n!"self") n!"pending") .nil) (.dict .nil)) (
  .cons (.assign (.cons (.attr (.name n!"self") n!"anchor") .nil) (.ifExp (.compare (.name n!"anchor") [.is] (.cons (.const .none) .nil)) (.const .none) (.call (.name n!"Path") (.cons (.name n!"anchor") .nil) [] .nil))) (
  .cons (.assign (.cons (.attr (.name n!"self") n!"mark") .nil) (.const .none)) (
  .cons (.try_ epOpen_try epOpen_handler .nil .nil) .nil)))) := rfl

end BCRun
