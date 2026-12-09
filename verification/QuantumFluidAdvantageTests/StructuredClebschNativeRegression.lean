import QuantumFluidAdvantage.StructuredClebschPreparation.NativeNonperiodicity
import QuantumFluidAdvantage.StructuredClebschPreparation.NativeSeparation

set_option autoImplicit false
namespace QuantumFluidAdvantageTests.StructuredClebschNative
open QuantumAlgorithmOpenQuestion.StructuredClebschPreparation

-- Independent literal matrices: no abstract gate, eigenvalue or density premise.
private noncomputable def hGate : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt 2 : ℂ)/2, (Real.sqrt 2 : ℂ)/2;
     (Real.sqrt 2 : ℂ)/2, -(Real.sqrt 2 : ℂ)/2]
private noncomputable def tGate : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1,0;0,(Real.sqrt 2 : ℂ)*(1+Complex.I)/2]
private noncomputable def tdGate : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1,0;0,(Real.sqrt 2 : ℂ)*(1-Complex.I)/2]

private lemma native_word_literal :
    wordMatrix [.H,.T,.H,.Td] = tdGate * hGate * tGate * hGate := by
  change tdGate * (hGate * (tGate * (hGate * 1))) = _
  simp only [Matrix.mul_one,Matrix.mul_assoc]

example : wordMatrix [.H,.T,.H,.Td] = tdGate * hGate * tGate * hGate :=
  native_word_literal

example (z : ℂ) :
    Matrix.det (tdGate * hGate * tGate * hGate - z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      z^2 - (1+(Real.sqrt 2 : ℂ)/2)*z+1 := by
  have h := nativeGenerator_characteristic z
  change Matrix.det (wordMatrix [.H,.T,.H,.Td] - z • (1 : QubitMatrix)) = _ at h
  rw [native_word_literal] at h
  exact h

example (z : ℂ) (n : ℕ) (hn : 0<n)
    (h : Matrix.det (tdGate * hGate * tGate * hGate -
      z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0) : z^n ≠ 1 := by
  apply nativeGenerator_eigenvalue_no_root_of_unity z _ n hn
  rw [native_word_literal]
  exact h

example (z : ℂ) (h : 2*z^4-4*z^3+5*z^2-4*z+2=0)
    (n : ℕ) (hn : 0<n) : z^n≠1 :=
  nativeEigenPolynomial_no_root_of_unity z h n hn

-- Fixed integer polynomial and explicit Sylvester size: no integral coprimality promise.
example (q : ℕ) (hq : 0<q) :
    Polynomial.resultant
      (2*Polynomial.X^4-4*Polynomial.X^3+5*Polynomial.X^2-4*Polynomial.X+2 : Polynomial ℤ)
      (Polynomial.X^q-1) 4 q ≠ 0 :=
  NativeSeparation.integer_resultant_ne_zero q hq

example (z : ℂ) (h : 2*z^4-4*z^3+5*z^2-4*z+2=0)
    (q : ℕ) (hq : 0<q) : 1/(2^(q+3):ℝ) ≤ ‖z^q-1‖ :=
  NativeSeparation.spectral_separation z h q hq

example (z : ℂ) (q : ℕ) (hq : 0<q)
    (h : Matrix.det (tdGate * hGate * tGate * hGate -
      z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0) :
    1/(2^(q+3):ℝ) ≤ ‖z^q-1‖ := by
  apply NativeSeparation.nativeGenerator_eigenvalue_separation z _ q hq
  rw [native_word_literal]
  exact h

#print axioms NativeSeparation.integer_resultant_ne_zero
#print axioms NativeSeparation.spectral_separation
#print axioms NativeSeparation.nativeGenerator_eigenvalue_separation

#print axioms nativeGenerator_eigenvalue_no_root_of_unity
#print axioms nativeEigenPolynomial_no_root_of_unity
end QuantumFluidAdvantageTests.StructuredClebschNative
