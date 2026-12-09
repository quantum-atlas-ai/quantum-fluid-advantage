import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Nonperiodicity of the structured-Clebsch compiler's native generator

The chronological word `[H,T,H,Td]` is the exact generator used by the
quantitative fallback in the associated pursuit. We prove its eigenvalues
cannot be roots of unity. Integer trace coefficients have an odd rational
component, whereas a hypothetical finite return would have an even one.

This module proves the nonperiodicity step only: it does not formalize the
resultant separation bound, the quantitative compiler, or physical SCWF error.
-/

set_option autoImplicit false
namespace QuantumAlgorithmOpenQuestion.StructuredClebschPreparation

noncomputable def sqrtTwoC : ℂ := (Real.sqrt 2 : ℝ)

lemma sqrtTwoC_sq : sqrtTwoC ^ 2 = 2 := by
  have h : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  unfold sqrtTwoC
  exact_mod_cast h

lemma eval_sqrt_injective (a b c e : ℤ)
    (h : (a : ℂ) + b*sqrtTwoC = c + e*sqrtTwoC) : a = c ∧ b = e := by
  have hr : (a : ℝ) + b*Real.sqrt 2 = c + e*Real.sqrt 2 := by
    have hh := congrArg Complex.re h
    simpa [sqrtTwoC] using hh
  have hb : b = e := by
    by_contra hbe
    have hn : (b-e:ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hbe
    have heq : Real.sqrt 2 = ((c-a:ℤ):ℝ)/((b-e:ℤ):ℝ) := by
      push_cast
      apply (eq_div_iff hn).2
      nlinarith [hr]
    exact irrational_sqrt_two.ne_rational (c-a) (b-e) heq
  subst e
  constructor
  · exact_mod_cast (show (a:ℝ)=c by linarith [hr])
  · rfl

/-- Integer coefficients of the scaled eigenvalue power sum in `ℤ[√2]`. -/
def traceCoeffs : ℕ → ℤ × ℤ
  | 0 => (2,0)
  | 1 => (1,1)
  | n+2 => let p := traceCoeffs (n+1); let q := traceCoeffs n
           (p.1+2*p.2-2*q.1,p.1+p.2-2*q.2)

lemma traceCoeffs_odd (n : ℕ) : (traceCoeffs (n+1)).1 % 2 = 1 := by
  induction n with
  | zero => norm_num [traceCoeffs]
  | succ n ih =>
    simp only [traceCoeffs] at *
    omega


def evalPair (d : ℂ) (p : ℤ × ℤ) : ℂ := p.1 + p.2*d

lemma evalPair_injective (d : ℂ) (hd : d^2=2) (p q : ℤ × ℤ)
    (h : evalPair d p = evalPair d q) : p = q := by
  have hmul : (d-sqrtTwoC)*(d+sqrtTwoC)=0 := by
    linear_combination hd - sqrtTwoC_sq
  rcases mul_eq_zero.mp hmul with hp | hp
  · have heq := sub_eq_zero.mp hp
    subst d
    exact Prod.ext (eval_sqrt_injective p.1 p.2 q.1 q.2 h).1
      (eval_sqrt_injective p.1 p.2 q.1 q.2 h).2
  · have heq : d = -sqrtTwoC := by linear_combination hp
    have hh : (p.1:ℂ)+(-p.2:ℤ)*sqrtTwoC = q.1+(-q.2:ℤ)*sqrtTwoC := by
      simpa [evalPair,heq] using h
    obtain ⟨ha,hb⟩ := eval_sqrt_injective p.1 (-p.2) q.1 (-q.2) hh
    exact Prod.ext ha (neg_injective hb)

def sqrtPowCoeffs : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 => (2*(sqrtPowCoeffs n).2,(sqrtPowCoeffs n).1)

lemma eval_sqrtPow (d : ℂ) (hd : d^2=2) (n : ℕ) :
    evalPair d (sqrtPowCoeffs n) = d^n := by
  induction n with
  | zero => simp [sqrtPowCoeffs,evalPair]
  | succ n ih =>
    rw [pow_succ,←ih]
    simp only [sqrtPowCoeffs,evalPair]
    push_cast
    linear_combination -(sqrtPowCoeffs n).2*hd

lemma eval_trace_next (d : ℂ) (hd : d^2=2) (n : ℕ) :
    evalPair d (traceCoeffs (n+2)) =
      (d+1)*evalPair d (traceCoeffs (n+1))-2*evalPair d (traceCoeffs n) := by
  simp only [traceCoeffs,evalPair]
  push_cast
  linear_combination -(traceCoeffs (n+1)).2*hd

lemma power_sum_next (d z : ℂ) (hd : d^2=2) (hz : z≠0)
    (ht : d*(z+z⁻¹)=d+1) (n : ℕ) :
    (d*z)^(n+2)+(d*z⁻¹)^(n+2) =
      (d+1)*((d*z)^(n+1)+(d*z⁻¹)^(n+1))-2*((d*z)^n+(d*z⁻¹)^n) := by
  have hsum : d*z+d*z⁻¹=d+1 := by linear_combination ht
  have hprod : (d*z)*(d*z⁻¹)=2 := by
    calc
      (d*z)*(d*z⁻¹)=d^2*(z*z⁻¹) := by ring
      _ = 2 := by rw [hd,mul_inv_cancel₀ hz];norm_num
  calc
    _ = (d*z+d*z⁻¹)*((d*z)^(n+1)+(d*z⁻¹)^(n+1))-
        ((d*z)*(d*z⁻¹))*((d*z)^n+(d*z⁻¹)^n) := by simp only [pow_succ];ring
    _ = _ := by rw [hsum,hprod]

lemma eval_trace (d z : ℂ) (hd : d^2=2) (hz : z≠0)
    (ht : d*(z+z⁻¹)=d+1) (n : ℕ) :
    evalPair d (traceCoeffs n) = (d*z)^n+(d*z⁻¹)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => norm_num [traceCoeffs,evalPair]
    | succ n =>
      cases n with
      | zero =>
        simp only [traceCoeffs,evalPair]
        linear_combination -ht
      | succ n =>
        rw [eval_trace_next d hd n,ih (n+1) (by omega),ih n (by omega)]
        exact (power_sum_next d z hd hz ht n).symm

lemma power_ne_one_of_scaled_trace (d z : ℂ) (hd : d^2=2)
    (hz : z≠0) (ht : d*(z+z⁻¹)=d+1) (n : ℕ) (hn : 0<n) : z^n≠1 := by
  intro hpow
  have hsum := eval_trace d z hd hz ht n
  rw [mul_pow,mul_pow,hpow,inv_pow,hpow] at hsum
  simp only [inv_one,mul_one] at hsum
  have hp := eval_sqrtPow d hd n
  have heq : evalPair d (traceCoeffs n) =
      evalPair d (2*(sqrtPowCoeffs n).1,2*(sqrtPowCoeffs n).2) := by
    simp only [evalPair] at *
    push_cast
    linear_combination hsum - 2*hp
  have hc := congrArg Prod.fst (evalPair_injective d hd _ _ heq)
  cases n with
  | zero => omega
  | succ n =>
    have hodd := traceCoeffs_odd n
    change (traceCoeffs (n+1)).1 = 2*(sqrtPowCoeffs (n+1)).1 at hc
    omega

/-- The primitive integer quartic annihilating the native generator eigenvalues. -/
def nativeEigenPolynomial (z : ℂ) : ℂ := 2*z^4-4*z^3+5*z^2-4*z+2

theorem nativeEigenPolynomial_no_root_of_unity (z : ℂ) (hzp : nativeEigenPolynomial z=0)
    (n : ℕ) (hn : 0<n) : z^n≠1 := by
  have hz : z≠0 := by intro h;subst z;norm_num [nativeEigenPolynomial] at hzp
  let t := z+z⁻¹
  let d := 2*(t-1)
  have hmul : (2*t^2-4*t+1)*z^2=nativeEigenPolynomial z := by
    dsimp [t,nativeEigenPolynomial]
    field_simp [hz]
    ring
  have ht : 2*t^2-4*t+1=0 := by
    have hh : (2*t^2-4*t+1)*z^2=0 := hmul.trans hzp
    exact (mul_eq_zero.mp hh).resolve_right (pow_ne_zero 2 hz)
  have hd : d^2=2 := by dsimp [d];linear_combination 2*ht
  have hdt : d*(z+z⁻¹)=d+1 := by
    change d*t=d+1
    dsimp [d]
    linear_combination ht
  exact power_ne_one_of_scaled_trace d z hd hz hdt n hn


abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

inductive NativeGate where
  | H | S | Sd | T | Td
  deriving DecidableEq, Repr

noncomputable def nativeMatrix : NativeGate → QubitMatrix
  | .H => !![sqrtTwoC/2, sqrtTwoC/2; sqrtTwoC/2, -sqrtTwoC/2]
  | .S => !![1, 0; 0, Complex.I]
  | .Sd => !![1, 0; 0, -Complex.I]
  | .T => !![1, 0; 0, sqrtTwoC*(1+Complex.I)/2]
  | .Td => !![1, 0; 0, sqrtTwoC*(1-Complex.I)/2]

/-- Gates are listed in execution order: the first gate acts first. -/
noncomputable def wordMatrix (w : List NativeGate) : QubitMatrix :=
  w.foldl (fun acc g => nativeMatrix g * acc) 1

noncomputable def nativeGenerator : QubitMatrix := wordMatrix [.H,.T,.H,.Td]

lemma hth_matrix : nativeMatrix .H * nativeMatrix .T * nativeMatrix .H =
    !![(2+sqrtTwoC+sqrtTwoC*Complex.I)/4, (2-sqrtTwoC-sqrtTwoC*Complex.I)/4;
       (2-sqrtTwoC-sqrtTwoC*Complex.I)/4, (2+sqrtTwoC+sqrtTwoC*Complex.I)/4] := by
  have hd := sqrtTwoC_sq
  have hd3 : sqrtTwoC^3 = 2*sqrtTwoC := by
    calc
      _ = sqrtTwoC^2*sqrtTwoC := by ring
      _ = _ := by rw [hd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nativeMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [hd3,hd] <;> ring

lemma nativeGenerator_matrix : nativeGenerator =
    !![(2+sqrtTwoC)/4+Complex.I*sqrtTwoC/4, (2-sqrtTwoC)/4-Complex.I*sqrtTwoC/4;
       (sqrtTwoC-2)/4-Complex.I*sqrtTwoC/4, (2+sqrtTwoC)/4-Complex.I*sqrtTwoC/4] := by
  have hd := sqrtTwoC_sq
  have hm : nativeGenerator = nativeMatrix .Td *
      (nativeMatrix .H * nativeMatrix .T * nativeMatrix .H) := by
    simp [nativeGenerator,wordMatrix,Matrix.mul_assoc]
  rw [hm,hth_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nativeMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [Complex.I_sq,hd] <;> ring

lemma nativeGenerator_characteristic (z : ℂ) :
    Matrix.det (nativeGenerator - z • (1 : QubitMatrix)) =
      z^2 - (1+sqrtTwoC/2)*z+1 := by
  rw [nativeGenerator_matrix,Matrix.det_fin_two]
  norm_num [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply]
  ring_nf
  norm_num [Complex.I_sq,sqrtTwoC_sq]
  ring

/-- The literal four-gate matrix has no root-of-unity eigenvalue. -/
theorem nativeGenerator_eigenvalue_no_root_of_unity (z : ℂ)
    (h : Matrix.det (wordMatrix [.H,.T,.H,.Td] - z • (1 : QubitMatrix)) = 0)
    (n : ℕ) (hn : 0<n) : z^n ≠ 1 := by
  have hc : z^2-(1+sqrtTwoC/2)*z+1=0 := by
    simpa only [←nativeGenerator_characteristic,nativeGenerator] using h
  have hp : nativeEigenPolynomial z=0 := by
    have hm := congrArg (fun v : ℂ => 2*(z^2-(1-sqrtTwoC/2)*z+1)*v) hc
    dsimp [nativeEigenPolynomial] at *
    linear_combination (norm := ring_nf) hm + z^2*sqrtTwoC_sq/2
  exact nativeEigenPolynomial_no_root_of_unity z hp n hn

end QuantumAlgorithmOpenQuestion.StructuredClebschPreparation
