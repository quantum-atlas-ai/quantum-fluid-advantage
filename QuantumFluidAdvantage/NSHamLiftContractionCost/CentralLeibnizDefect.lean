import Init.Data.Rat

/-!

# Exact four-point central-difference Leibniz defect

This rational four-point witness fixes the discrete product-rule discrepancy
used in the model audit of the semi-discrete Navier–Stokes lift.
-/

set_option autoImplicit false
set_option warningAsError true

namespace NSHamLiftCentralLeibniz

/-- A concrete four-point periodic grid vector. -/
structure V4 where
  x0 : Rat
  x1 : Rat
  x2 : Rat
  x3 : Rat
  deriving DecidableEq

/-- Pointwise vector subtraction. -/
def sub (v w : V4) : V4 where
  x0 := v.x0 - w.x0
  x1 := v.x1 - w.x1
  x2 := v.x2 - w.x2
  x3 := v.x3 - w.x3

/-- The periodic central difference `D v_i = (v_{i+1}-v_{i-1})/2`. -/
def centralDifference (v : V4) : V4 where
  x0 := (v.x1 - v.x3) / 2
  x1 := (v.x2 - v.x0) / 2
  x2 := (v.x3 - v.x1) / 2
  x3 := (v.x0 - v.x2) / 2

/-- The exact witness `f=(1,2,4,8)` from the finite model audit. -/
def witness : V4 where
  x0 := 1
  x1 := 2
  x2 := 4
  x3 := 8

/-- Pointwise squaring of a grid vector. -/
def square (v : V4) : V4 where
  x0 := v.x0 * v.x0
  x1 := v.x1 * v.x1
  x2 := v.x2 * v.x2
  x3 := v.x3 * v.x3

/-- The pointwise product-rule candidate `(D f) f + f (D f)`. -/
def productRuleCandidate (v : V4) : V4 where
  x0 := 2 * v.x0 * (centralDifference v).x0
  x1 := 2 * v.x1 * (centralDifference v).x1
  x2 := 2 * v.x2 * (centralDifference v).x2
  x3 := 2 * v.x3 * (centralDifference v).x3

/-- The discrete product-rule discrepancy `D(v^2) - ((D v) v + v (D v))`. -/
def defect (v : V4) : V4 :=
  sub (centralDifference (square v)) (productRuleCandidate v)

/-- The exact defect witnesses the failure of the discrete product rule. -/
theorem central_difference_leibniz_defect_witness :
    defect witness = ⟨-24, 3 / 2, 6, 33 / 2⟩ := by
  decide +kernel

end NSHamLiftCentralLeibniz
