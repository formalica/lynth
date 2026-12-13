module

public import Init.Data.List.Lemmas

/-! A fold compiler carries syntax between steps. Its denotation theorem is
independent of the representation, accumulator type, and number of rows. -/

namespace Lynth.Finite.ReifiedFold

universe u v w
variable {Row : Type u} {State : Type v} {Value : Type w}

@[expose, noinline] public def foldList (rows : List Row)
    (program : Row → State → State) (initial : State) : State :=
  rows.foldl (fun state row => program row state) initial

public theorem correct (rows : List Row) (program : Row → State → State)
    (observe : State → Value) (step : Value → Row → Value)
    (initial : State) (value : Value)
    (hstep : ∀ row state, observe (program row state) = step (observe state) row)
    (hinitial : observe initial = value) :
    observe (foldList rows program initial) = rows.foldl step value := by
  induction rows generalizing initial value with
  | nil => exact hinitial
  | cons row rest ih =>
    change observe (foldList rest program (program row initial)) =
      rest.foldl step (step value row)
    apply ih
    exact (hstep row initial).trans (congrArg (fun value => step value row) hinitial)

end Lynth.Finite.ReifiedFold
