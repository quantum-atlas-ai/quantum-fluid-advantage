import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!

# A finite rational Gram witness for the nonlinear-fluid interface

This module fixes the four complex two-component amplitudes used by the
representation-layer certificate and proves their exact Gram entries.  It also
proves the narrow inner-product-preservation contradiction: no map whose
environment inner products preserve the source Gram entries can send the two
initial vectors to the two evolved target vectors.

This is not a formalization of a general CPTP channel, Stinespring dilation,
trace-distance monotonicity, or a tensor-power consumer.  Those remain separate
bridges.
-/

set_option autoImplicit false

namespace QuantumFluidAdvantage.NonlinearQuantumFluidFramework

/-- The conjugate-linear-in-the-first-argument finite Gram entry on `Fin 2 → ℂ`. -/
def gram (x y : Fin 2 → ℂ) : ℂ :=
  (starRingEnd ℂ (x 0)) * y 0 + (starRingEnd ℂ (x 1)) * y 1

/-- The first initial amplitude `a=(3/5,4/5)`. -/
noncomputable def witnessA : Fin 2 → ℂ := ![3 / 5, 4 / 5]

/-- The second initial amplitude `b=(4/5,3/5)`. -/
noncomputable def witnessB : Fin 2 → ℂ := ![4 / 5, 3 / 5]

/-- The first evolved amplitude `a'=(3/5,-4i/5)`. -/
noncomputable def witnessA' : Fin 2 → ℂ := ![3 / 5, -4 * Complex.I / 5]

/-- The second evolved amplitude `b'=(-4i/5,3/5)`. -/
noncomputable def witnessB' : Fin 2 → ℂ := ![-4 * Complex.I / 5, 3 / 5]

/-- The first input has unit squared norm in the finite Gram convention. -/
lemma gram_self_witnessA : gram witnessA witnessA = 1 := by
  unfold gram witnessA
  norm_num [Complex.conj_ofReal, Complex.conj_ofNat, map_div]

/-- The second input has unit squared norm in the finite Gram convention. -/
lemma gram_self_witnessB : gram witnessB witnessB = 1 := by
  unfold gram witnessB
  norm_num [Complex.conj_ofReal, Complex.conj_ofNat, map_div]

/-- The first evolved amplitude has unit squared norm. -/
lemma gram_self_witnessA' : gram witnessA' witnessA' = 1 := by
  unfold gram witnessA'
  norm_num [Complex.conj_ofReal, Complex.conj_ofNat, Complex.conj_I, map_div]
  field_simp [Complex.I_mul_I]
  rw [Complex.I_sq]
  norm_num

/-- The second evolved amplitude has unit squared norm. -/
lemma gram_self_witnessB' : gram witnessB' witnessB' = 1 := by
  unfold gram witnessB'
  norm_num [Complex.conj_ofReal, Complex.conj_ofNat, Complex.conj_I, map_div]
  field_simp [Complex.I_mul_I]
  rw [Complex.I_sq]
  norm_num

/-- The two inputs have exact overlap `24/25`. -/
lemma gram_witnessA_witnessB : gram witnessA witnessB = 24 / 25 := by
  unfold gram witnessA witnessB
  norm_num [Complex.conj_ofReal, Complex.conj_ofNat, map_div]

/-- The two evolved amplitudes are orthogonal. -/
lemma gram_witnessA'_witnessB' : gram witnessA' witnessB' = 0 := by
  unfold gram witnessA' witnessB'
  norm_num [Complex.conj_ofReal, Complex.conj_ofNat, Complex.conj_I, map_div]
  field_simp [Complex.I_mul_I]
  norm_num

/-- An arbitrary environmentGram function preserved by an arbitrary embedding. -/
theorem no_gram_embedding
    {E : Type*} (F : (Fin 2 → ℂ) → E) (environmentGram : E → E → ℂ)
    (hpres : ∀ x y, environmentGram (F x) (F y) = gram x y)
    (targetA targetB : E) (ha : F witnessA = targetA) (hb : F witnessB = targetB)
    (horthogonal : environmentGram targetA targetB = 0) : False := by
  have h : environmentGram targetA targetB = 24 / 25 := by
    rw [← ha, ← hb, hpres, gram_witnessA_witnessB]
  rw [horthogonal] at h
  norm_num at h

end QuantumFluidAdvantage.NonlinearQuantumFluidFramework
