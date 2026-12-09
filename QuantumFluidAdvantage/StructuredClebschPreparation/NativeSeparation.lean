import QuantumFluidAdvantage.StructuredClebschPreparation.NativeNonperiodicity
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# Quantitative separation of the actual native generator eigenvalues

This module consumes NativeNonperiodicity and bounds the distance from any
positive return to 1 using an integer Sylvester determinant. It proves the
spectral separation step used by the structured-Clebsch compiler, not Euler
coverage, numerical verification, search termination or the physical endpoint.
-/

set_option autoImplicit false
namespace QuantumAlgorithmOpenQuestion.StructuredClebschPreparation.NativeSeparation
open Polynomial

noncomputable def spectralPolynomial : ℤ[X] := 2*X^4-4*X^3+5*X^2-4*X+2
noncomputable def turnPolynomial (q : ℕ) : ℤ[X] := X^q-1

lemma spectralPolynomial_complex_eval (z : ℂ) :
    (spectralPolynomial.map (Int.castRingHom ℂ)).eval z = nativeEigenPolynomial z := by
  simp [spectralPolynomial,nativeEigenPolynomial]

lemma complex_coprime (q : ℕ) (hq : 0<q) :
    IsCoprime (spectralPolynomial.map (Int.castRingHom ℂ))
      ((turnPolynomial q).map (Int.castRingHom ℂ)) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2
  intro z
  by_cases hp : nativeEigenPolynomial z = 0
  · right
    have hn := nativeEigenPolynomial_no_root_of_unity z hp q hq
    simpa [turnPolynomial] using sub_ne_zero.mpr hn
  · left
    simpa [spectralPolynomial,nativeEigenPolynomial] using hp

lemma spectralPolynomial_complex_degree :
    (spectralPolynomial.map (Int.castRingHom ℂ)).natDegree = 4 := by
  simp only [spectralPolynomial,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_ofNat,Polynomial.map_X]
  compute_degree!

lemma turnPolynomial_complex_degree (q : ℕ) :
    ((turnPolynomial q).map (Int.castRingHom ℂ)).natDegree = q := by
  simp only [turnPolynomial,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one]
  exact natDegree_X_pow_sub_C (R := ℂ) (r := 1)

/-- An actual integer Sylvester determinant, not a coprimality assertion over Z. -/
theorem integer_resultant_ne_zero (q : ℕ) (hq : 0<q) :
    Polynomial.resultant spectralPolynomial (turnPolynomial q) 4 q ≠ 0 := by
  have hc := Polynomial.resultant_ne_zero _ _ (complex_coprime q hq)
  rw [spectralPolynomial_complex_degree,turnPolynomial_complex_degree] at hc
  rw [Polynomial.resultant_map_map] at hc
  intro h
  apply hc
  rw [h,map_zero]

/-- The elementary unit-circle bridge for the two real trace factors. -/
lemma quadratic_root_norm (t : ℝ) (ht : t^2<4) (z : ℂ)
    (hz : z^2-(t:ℂ)*z+1=0) : ‖z‖=1 := by
  have hr : z.re^2-z.im^2-t*z.re+1=0 := by
    have hh := congrArg Complex.re hz
    simpa [pow_two] using hh
  have hi : z.im*(2*z.re-t)=0 := by
    have hh := congrArg Complex.im hz
    simp only [pow_two,Complex.add_im,Complex.sub_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_im,Complex.zero_im,
      zero_mul,add_zero] at hh
    linear_combination hh
  have hy : z.im≠0 := by
    intro hy
    rw [hy] at hr
    nlinarith [sq_nonneg (2*z.re-t)]
  have hx := (mul_eq_zero.mp hi).resolve_left hy
  have hn : Complex.normSq z=1 := by
    rw [Complex.normSq_apply]
    linear_combination -hr + z.re*hx
  rw [Complex.norm_def,hn,Real.sqrt_one]


lemma spectral_root_norm (z : ℂ) (hp : nativeEigenPolynomial z=0) : ‖z‖=1 := by
  have hf : (z^2-(1+sqrtTwoC/2)*z+1)*(z^2-(1-sqrtTwoC/2)*z+1)=0 := by
    dsimp [nativeEigenPolynomial] at hp
    linear_combination hp/2 - z^2*sqrtTwoC_sq/4
  have hsq : (Real.sqrt 2)^2=(2:ℝ) := Real.sq_sqrt (by norm_num)
  rcases mul_eq_zero.mp hf with h | h
  · apply quadratic_root_norm (1+Real.sqrt 2/2) (by nlinarith [Real.sqrt_nonneg 2]) z
    simpa [sqrtTwoC] using h
  · apply quadratic_root_norm (1-Real.sqrt 2/2) (by nlinarith [Real.sqrt_nonneg 2]) z
    simpa [sqrtTwoC] using h

lemma complex_product_bound (s : Multiset ℂ) (h : ∀ x ∈ s, ‖x‖≤2) :
    ‖s.prod‖ ≤ (2:ℝ)^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, ‖x‖≤2 := fun x hx => h x (Multiset.mem_cons_of_mem hx)
    calc
      _ = ‖a‖*‖s.prod‖ := by simp
      _ ≤ 2*(2:ℝ)^s.card := mul_le_mul ha (ih hs) (norm_nonneg _) (by norm_num)
      _ = _ := by simp [pow_succ];ring

lemma spectralPolynomial_complex_leading :
    (spectralPolynomial.map (Int.castRingHom ℂ)).leadingCoeff = 2 := by
  rw [←Polynomial.coeff_natDegree,spectralPolynomial_complex_degree]
  simp only [spectralPolynomial,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_ofNat,Polynomial.map_X]
  compute_degree!

/-- Quantitative nonreturn, with the integer resultant and three other roots charged. -/
theorem spectral_separation (z : ℂ) (hp : nativeEigenPolynomial z=0)
    (q : ℕ) (hq : 0<q) : 1/(2^(q+3):ℝ) ≤ ‖z^q-1‖ := by
  classical
  let P : ℂ[X] := spectralPolynomial.map (Int.castRingHom ℂ)
  let Q : ℂ[X] := (turnPolynomial q).map (Int.castRingHom ℂ)
  let R : ℤ := Polynomial.resultant spectralPolynomial (turnPolynomial q) 4 q
  let s := P.roots
  have hP : P≠0 := by
    intro h
    have hd : P.natDegree=4 := spectralPolynomial_complex_degree
    rw [h,Polynomial.natDegree_zero] at hd
    norm_num at hd
  have hz : z∈s := by
    apply (Polynomial.mem_roots hP).2
    change P.eval z=0
    exact (spectralPolynomial_complex_eval z).trans hp
  have hcard : s.card=4 := by
    calc
      _ = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
      _ = 4 := spectralPolynomial_complex_degree
  have hothercard : (s.erase z).card=3 := by
    rw [Multiset.card_erase_of_mem hz,hcard]
    norm_num
  have hothers : ‖((s.erase z).map (fun w : ℂ => w^q-1)).prod‖ ≤ 8 := by
    have hb := complex_product_bound ((s.erase z).map (fun w : ℂ => w^q-1))
    rw [Multiset.card_map,hothercard] at hb
    norm_num only [show (2:ℝ)^3=8 by norm_num] at hb
    apply hb
    intro v hv
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hv
    have hwP : P.eval w=0 := (Polynomial.mem_roots hP).1 (Multiset.mem_of_mem_erase hw)
    have hwNorm : ‖w‖=1 := spectral_root_norm w ((spectralPolynomial_complex_eval w).symm.trans hwP)
    calc
      ‖w^q-1‖ ≤ ‖w^q‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow,hwNorm]
  have hR : R≠0 := integer_resultant_ne_zero q hq
  have hRlower : (1:ℝ)≤‖(R:ℂ)‖ := by
    rw [←norm_natAbs R,Complex.norm_natCast]
    exact_mod_cast (Nat.succ_le_iff.mpr (Int.natAbs_pos.mpr hR))
  have heq : (R:ℂ)=(2:ℂ)^q*(s.map (fun w : ℂ => w^q-1)).prod := by
    have he := Polynomial.resultant_eq_prod_eval P Q q
      (le_of_eq (turnPolynomial_complex_degree q)) (IsAlgClosed.splits P)
    rw [show P.natDegree=4 from spectralPolynomial_complex_degree,
      show P.leadingCoeff=2 from spectralPolynomial_complex_leading] at he
    rw [Polynomial.resultant_map_map] at he
    simpa [R,Q,turnPolynomial] using he
  have hprod : ‖(R:ℂ)‖=(2:ℝ)^q*(‖z^q-1‖*‖((s.erase z).map (fun w : ℂ => w^q-1)).prod‖) := by
    rw [←Multiset.cons_erase hz] at heq
    simpa [norm_mul,norm_pow] using congrArg (fun x : ℂ => ‖x‖) heq
  have hupper : ‖(R:ℂ)‖ ≤ (2:ℝ)^(q+3)*‖z^q-1‖ := by
    calc
      _ = (2:ℝ)^q*(‖z^q-1‖*‖((s.erase z).map (fun w : ℂ => w^q-1)).prod‖) := hprod
      _ ≤ (2:ℝ)^q*(‖z^q-1‖*8) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hothers (norm_nonneg _)) (by positivity)
      _ = _ := by rw [pow_add];norm_num;ring
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2^(q+3))).2
  simpa [mul_comm] using hRlower.trans hupper


/-- Literal native-word consumer of the quantitative spectral separation bound. -/
theorem nativeGenerator_eigenvalue_separation (z : ℂ)
    (h : Matrix.det (wordMatrix [.H,.T,.H,.Td] - z • (1 : QubitMatrix))=0)
    (q : ℕ) (hq : 0<q) : 1/(2^(q+3):ℝ) ≤ ‖z^q-1‖ := by
  have hc : z^2-(1+sqrtTwoC/2)*z+1=0 := by
    simpa only [←nativeGenerator_characteristic,nativeGenerator] using h
  have hp : nativeEigenPolynomial z=0 := by
    have hm := congrArg (fun v : ℂ => 2*(z^2-(1-sqrtTwoC/2)*z+1)*v) hc
    dsimp [nativeEigenPolynomial] at *
    linear_combination (norm := ring_nf) hm + z^2*sqrtTwoC_sq/2
  exact spectral_separation z hp q hq

end QuantumAlgorithmOpenQuestion.StructuredClebschPreparation.NativeSeparation
