module

public import QuantumFluidAdvantage.MhdVectorQuantumPreconditioning.MhdNonharmonicReadout

/-! Strict consumers for the published integer bridge. -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open QuantumFluidAdvantage.MhdVectorQuantumPreconditioning

-- The strict consumer fixes the commuting-shift and integer readout signatures.
example {V : Type} (x y z : V → V) (a b c : V → Int)
    (hxy : ∀ i, y (x i) = x (y i)) (hxz : ∀ i, z (x i) = x (z i))
    (hyz : ∀ i, z (y i) = y (z i)) (i : V) :
    div x y z (curl x y z a b c) i = 0 :=
  div_curl x y z a b c hxy hxz hyz i

example (gain : Int) (bits : List Bool) :
    (bits.map (fun bit => if bit then gain else 0)).sum =
      gain * (bits.map (fun bit => if bit then (1 : Int) else 0)).sum :=
  calibrated_bit_sum gain bits

private def flipSite : Bool → Bool := Bool.not

private def potential (i : Bool) : Int := if i then 7 else -2

-- The potential has a nonzero discrete derivative on a two-site periodic grid.
example : (curl flipSite flipSite id potential potential potential).1 false = 9 := by decide

example : div flipSite flipSite id (curl flipSite flipSite id potential potential potential) false = 0 :=
  div_curl flipSite flipSite id potential potential potential
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) false

example : ([true, false, true].map (fun bit => if bit then (-3 : Int) else 0)).sum = -6 :=
  calibrated_bit_sum (-3) [true, false, true]
