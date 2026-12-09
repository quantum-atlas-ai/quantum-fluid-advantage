module

public import QuantumFluidAdvantage.EntropicLBM.ELBMDensityBand

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open QuantumFluidAdvantage.ELBM

example :
    ∀ (e o u v : Int), 0 < e → 0 < o → e ≤ 3 * u → 3 * u ≤ 2 * e →
      o ≤ 3 * v → 3 * v ≤ 2 * o →
      0 < e - u + v ∧ 0 < o - v + u ∧
        e - u + v ≤ 2 * (o - v + u) ∧ o - v + u ≤ 2 * (e - u + v) :=
  streamedRatioBounds

example :
    ∀ (e o u v : Int), e ≤ 2 * o → e ≤ 3 * u → o ≤ 3 * v → e - u + v ≤ 5 * v :=
  streamedFractionFloor

example :
    ∀ (e o u v a A : Int), 0 < e → 2 * A < 3 * a → a < A → 0 < A →
      o ≤ 2 * e → 6 * A * u ≤ (3 * a + A) * e → 6 * A * v ≤ (3 * a + A) * o →
      A * v < a * (e - u + v) :=
  streamedFractionCap

-- At the lower boundary, the even parity starts at twice the odd density and
-- both outgoing fractions are one third. The next even fraction is one fifth.
example : (12 : Int) - 4 + 2 ≤ 5 * 2 :=
  streamedFractionFloor 12 6 4 2 (by decide) (by decide) (by decide)

-- Exchange the parities for the upper boundary. With a/A = 3/4 both
-- outgoing fractions attain the midpoint cap (3/4 + 1/3)/2 = 13/24.
example : (4 : Int) * 26 < 3 * (24 - 13 + 26) :=
  streamedFractionCap 24 48 13 26 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
