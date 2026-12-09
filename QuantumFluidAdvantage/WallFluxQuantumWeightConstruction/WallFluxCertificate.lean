module

public import QuantumFluidAdvantage.WallFluxQuantumWeightConstruction.WallFluxCoherent
public import QuantumFluidAdvantage.WallFluxQuantumWeightConstruction.WallFluxWeak
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Uniform certification from material words

The scan uses a reversible XOR read at each public address, then measures the
loaded cache. An exact rational affine calculation supplies the interval.
Correctness and the two lower bounds use the same legal-output predicate.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumFluidAdvantage.WallFluxQuantumWeightConstruction

/-- A selected raw bit is XORed into its own cache cell. -/
@[expose] public def readCacheBit {n : ℕ} (i : Fin n) (flag : Bool) :
    (Fin n → Bool) ≃ (Fin n → Bool) :=
  if flag then flipMaterialEquiv i else Equiv.refl _

/-- The amplitude table for a computational-basis address and a basis cache. -/
@[expose] public noncomputable def cacheBasis {n : ℕ} (i : Fin n) (cache : Fin n → Bool) :
    Amplitudes n (Fin n → Bool) := by
  classical
  exact fun j c => if j = i ∧ c = cache then 1 else 0

/-- A permutation of the address register acts as a reversible shared gate. -/
@[expose] public noncomputable def addressGate {n : ℕ} {W : Type*} [Fintype W]
    (e : Fin n ≃ Fin n) : SharedGate n W where
  act := fun s i z => s (e.symm i) z
  preservesMass := fun s => e.symm.sum_comp (addressMass s)
  preservesDistance := fun s t => e.symm.sum_comp (addressDistance s t)

/-- Requested addresses are routed from the home address, read once and routed
back. The two routing operations are explicit in every iteration. -/
@[expose] public noncomputable def coherentScanTape {n : ℕ} (home : Fin n) :
    List (Fin n) → List (CoherentOperation n (Fin n → Bool))
  | [] => []
  | i :: rest =>
    let route := CoherentOperation.gate (addressGate (Equiv.swap home i))
    route :: CoherentOperation.read (fun _ => readCacheBit i) :: route :: coherentScanTape home rest

/-- The scan charges one read per requested address and exactly two routing
gates per read, including when an address is repeated. -/
public theorem coherentScanTape_counts {n : ℕ} (home : Fin n) (cells : List (Fin n)) :
    (coherentScanTape home cells).countP CoherentOperation.isRead = cells.length ∧
    (coherentScanTape home cells).length = 3 * cells.length := by
  induction cells with
  | nil => simp [coherentScanTape]
  | cons i cells ih =>
    simp [coherentScanTape, List.countP_cons, CoherentOperation.isRead, ih]
    omega

/-- Routing a basis state changes only its address. -/
private theorem addressGate_cacheBasis {n : ℕ} (e : Fin n ≃ Fin n) (i : Fin n)
    (cache : Fin n → Bool) :
    (addressGate e).act (cacheBasis i cache) = cacheBasis (e i) cache := by
  funext j c
  simp only [addressGate, cacheBasis, Equiv.symm_apply_eq]

/-- The raw read transforms the occupied cache basis entry by its XOR permutation. -/
private theorem read_cacheBasis {n : ℕ} (bits : Fin n → Bool) (i : Fin n)
    (cache : Fin n → Bool) :
    (CoherentOperation.read (fun _ => readCacheBit i)).step bits (cacheBasis i cache) =
      cacheBasis i (readCacheBit i (bits i) cache) := by
  funext j c
  by_cases hj : j = i
  · subst j
    simp only [CoherentOperation.step, cacheBasis, Equiv.symm_apply_eq]
  · simp [CoherentOperation.step, cacheBasis, hj]

/-- One iteration returns the selector to home and updates just the chosen cache cell. -/
private theorem coherentScan_cons {n : ℕ} (home i : Fin n) (cells : List (Fin n))
    (bits cache : Fin n → Bool) :
    coherentRun bits (cacheBasis home cache) (coherentScanTape home (i :: cells)) =
      coherentRun bits (cacheBasis home (readCacheBit i (bits i) cache))
        (coherentScanTape home cells) := by
  change coherentRun bits
    ((addressGate (Equiv.swap home i)).act
      ((CoherentOperation.read (fun _ => readCacheBit i)).step bits
        ((addressGate (Equiv.swap home i)).act (cacheBasis home cache)))) _ = _
  rw [addressGate_cacheBasis, Equiv.swap_apply_left, read_cacheBasis,
    addressGate_cacheBasis, Equiv.swap_apply_right]

/-- On a list of distinct addresses, the final cache XORs precisely the
requested raw bits into the corresponding cells. -/
public theorem coherentScanTape_cache {n : ℕ} (home : Fin n) (bits cache : Fin n → Bool)
    (cells : List (Fin n)) (hcells : cells.Nodup) :
    coherentRun bits (cacheBasis home cache) (coherentScanTape home cells) =
      cacheBasis home (fun j => if j ∈ cells ∧ bits j = true then !cache j else cache j) := by
  induction cells generalizing cache with
  | nil => simp [coherentScanTape, coherentRun]
  | cons i cells ih =>
    rw [coherentScan_cons, ih _ (List.nodup_cons.mp hcells).2]
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      have hi : i ∉ cells := (List.nodup_cons.mp hcells).1
      cases bits i <;> simp [readCacheBit, flipMaterialEquiv, flipMaterial, hi]
    · have hcache : readCacheBit i (bits i) cache j = cache j := by
        cases bits i <;> simp [readCacheBit, flipMaterialEquiv, flipMaterial, h]
      simp [hcache, h]

/-- A full coherent scan from a blank cache recovers the entire raw vector. -/
public theorem coherentFullScan_cache {n : ℕ} (home : Fin n) (bits : Fin n → Bool) :
    coherentRun bits (cacheBasis home (fun _ => false)) (coherentScanTape home (List.finRange n)) =
      cacheBasis home bits := by
  rw [coherentScanTape_cache home bits _ _ (List.nodup_finRange n)]
  congr 1
  funext i
  cases bits i <;> simp

/-- The Born probability of a predicate true at the sole occupied basis entry is one. -/
public theorem cacheBasis_accept {n : ℕ} (home : Fin n) (cache : Fin n → Bool)
    (accept : Fin n → (Fin n → Bool) → Prop) (ha : accept home cache) :
    outputMass (cacheBasis home cache) accept = 1 := by
  classical
  unfold outputMass
  rw [Finset.sum_eq_single home]
  · rw [Finset.sum_eq_single cache]
    · norm_num [cacheBasis, ha]
    · intro c _ hc
      simp [cacheBasis, hc]
    · simp
  · intro i _ hi
    simp [cacheBasis, hi]
  · simp

/-- Rational interval endpoints after the raw material count has been decoded. -/
@[expose] public def intervalOfCount (base step radius : ℚ) (count : ℕ) : ℚ × ℚ :=
  let center := base + (count : ℚ) * step
  (center - radius, center + radius)

/-- Output endpoints are computed by rational arithmetic on the measured cache
using the same public calibration for every material input. -/
@[expose] public def calibratedInterval {n : ℕ} (base step radius : ℚ) (bits : Fin n → Bool) :
    ℚ × ℚ :=
  intervalOfCount base step radius (materialCount bits)

/-- Execute a classical scan and return an interval with its actual read trace. -/
@[expose] public def classicalWallScan {n : ℕ} (base step radius : ℚ) (bits : Fin n → Bool) :
    (ℚ × ℚ) × List (Fin n) :=
  let execution := materialScan bits (List.finRange n) 0
  (intervalOfCount base step radius execution.1, execution.2)

/-- The classical interval is computed from the scan count, without any further raw reads. -/
public theorem classicalWallScan_spec {n : ℕ} (base step radius : ℚ) (bits : Fin n → Bool) :
    (classicalWallScan base step radius bits).1 = calibratedInterval base step radius bits ∧
    (classicalWallScan base step radius bits).2.length = n := by
  obtain ⟨hcount, hreads⟩ := material_full_scan bits
  exact ⟨congrArg (intervalOfCount base step radius) hcount, hreads⟩

/-- Uniform model and calibration bounds imply that the actual rational output
contains the flux. Both the intercept error and the worst-case slope error
are paid for before examining any material words. -/
public theorem calibratedInterval_valid {n : ℕ} (flux : (Fin n → Bool) → ℝ)
    (base spacing : ℝ) (baseHat stepHat radius : ℚ)
    (hmodel : ∀ x, |flux x - (base + (materialCount x : ℝ) * spacing)| ≤ 3 * spacing / 64)
    (hcal : |base - (baseHat : ℝ)| + (n : ℝ) * |spacing - (stepHat : ℝ)| ≤ spacing / 128)
    (hrad : spacing / 16 ≤ (radius : ℝ) ∧ (radius : ℝ) ≤ spacing / 8)
    (bits : Fin n → Bool) :
    ValidFluxInterval (flux bits) spacing (calibratedInterval baseHat stepHat radius bits) := by
  have hc : materialCount bits ≤ n :=
    (Finset.card_filter_le _ _).trans (le_of_eq (by simp))
  have hcn : (materialCount bits : ℝ) ≤ n := by exact_mod_cast hc
  let exactCenter := base + (materialCount bits : ℝ) * spacing
  let rounded := (baseHat : ℝ) + (materialCount bits : ℝ) * (stepHat : ℝ)
  have hdiff : |exactCenter - rounded| ≤ spacing / 128 := by
    have he : exactCenter - rounded =
        (base - (baseHat : ℝ)) + (materialCount bits : ℝ) * (spacing - (stepHat : ℝ)) := by
      dsimp [exactCenter, rounded]
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (materialCount bits) : 0 ≤ (materialCount bits : ℝ))]
    exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hcn (abs_nonneg _))).trans hcal
  have h := (abs_sub_le (flux bits) exactCenter rounded).trans (add_le_add (hmodel bits) hdiff)
  have hspacing : 0 ≤ spacing := by
    have hn : 0 ≤ |base - (baseHat : ℝ)| + (n : ℝ) * |spacing - (stepHat : ℝ)| := by positivity
    linarith only [hcal, hn]
  have hm : |flux bits - rounded| ≤ (radius : ℝ) := by linarith only [h, hrad.1, hspacing]
  obtain ⟨hl, hr⟩ := abs_le.mp hm
  unfold ValidFluxInterval calibratedInterval intervalOfCount
  push_cast
  change rounded - (radius : ℝ) ≤ flux bits ∧ flux bits ≤ rounded + (radius : ℝ) ∧
    (rounded + (radius : ℝ)) - (rounded - (radius : ℝ)) ≤ spacing / 4
  exact ⟨by linarith only [hl], by linarith only [hr], by linarith only [hrad.2]⟩

/-- The complete promised family admits the same coherent tape and rational
readout. Every input is certified with probability one after exactly n raw
reads and 2n public routing gates. -/
public theorem coherent_wall_upper_bound {n : ℕ} (home : Fin n)
    (flux : (Fin n → Bool) → ℝ) (base spacing : ℝ) (baseHat stepHat radius : ℚ)
    (hmodel : ∀ x, |flux x - (base + (materialCount x : ℝ) * spacing)| ≤ 3 * spacing / 64)
    (hcal : |base - (baseHat : ℝ)| + (n : ℝ) * |spacing - (stepHat : ℝ)| ≤ spacing / 128)
    (hrad : spacing / 16 ≤ (radius : ℝ) ∧ (radius : ℝ) ≤ spacing / 8) :
    let tape := coherentScanTape home (List.finRange n)
    tape.countP CoherentOperation.isRead = n ∧ tape.length = 3 * n ∧
    ∀ x, outputMass (coherentRun x (cacheBasis home (fun _ => false)) tape)
      (fun _ c => ValidFluxInterval (flux x) spacing (calibratedInterval baseHat stepHat radius c)) = 1 := by
  have hcost := coherentScanTape_counts home (List.finRange n)
  rw [List.length_finRange] at hcost
  refine ⟨hcost.1, hcost.2, fun x => ?_⟩
  rw [coherentFullScan_cache]
  exact cacheBasis_accept home x _ (calibratedInterval_valid flux base spacing baseHat
    stepHat radius hmodel hcal hrad x)

/-- Matched query bounds for a single continuous family. The contract uses the
same legal output in every field, and each cost is read off its operation tape
or transcript. -/
public structure WallQueryBounds {n : ℕ} (home : Fin n)
    (flux : (Fin n → Bool) → ℝ) (spacing : ℝ) (baseHat stepHat radius : ℚ) : Prop where
  classicalUpper :
    ∀ x, ValidFluxInterval (flux x) spacing (classicalWallScan baseHat stepHat radius x).1 ∧
      (classicalWallScan baseHat stepHat radius x).2.length = n
  upper :
    let tape := coherentScanTape home (List.finRange n)
    tape.countP CoherentOperation.isRead = n ∧ tape.length = 3 * n ∧
    ∀ x, outputMass (coherentRun x (cacheBasis home (fun _ => false)) tape)
      (fun _ c => ValidFluxInterval (flux x) spacing (calibratedInterval baseHat stepHat radius c)) = 1
  randomizedLower :
    ∀ (S : Type) [Fintype S] (program : S → MaterialReadTree n (ℚ × ℚ)),
    (∀ x, 2 * Fintype.card S ≤ 3 *
      successfulSeeds program (fun x out => ValidFluxInterval (flux x) spacing out) x) →
    ∀ x, n * Fintype.card S ≤ 3 * ∑ s : S, ((program s).run x).2.length
  coherentLower :
    ∀ (W : Type) [Fintype W] (ops : List (CoherentOperation n W))
      (initial : Amplitudes n W) (readout : Fin n → W → ℚ × ℚ),
    stateMass initial = 1 →
    (∀ x, 2 / 3 ≤ outputMass (coherentRun x initial ops)
      (fun i z => ValidFluxInterval (flux x) spacing (readout i z))) →
    n ≤ 144 * ops.countP CoherentOperation.isRead

/-- A family-wide affine comparison and public calibration combine into
linear classical randomized and coherent raw-query bounds for the same
continuous weak flux and enclosure width. -/
public theorem wall_uniform_query_bounds {n : ℕ} (home : Fin n)
    (flux : (Fin n → Bool) → ℝ) (base spacing : ℝ) (baseHat stepHat radius : ℚ)
    (hs : 0 < spacing)
    (hmodel : ∀ x, |flux x - (base + (materialCount x : ℝ) * spacing)| ≤ 3 * spacing / 64)
    (hcal : |base - (baseHat : ℝ)| + (n : ℝ) * |spacing - (stepHat : ℝ)| ≤ spacing / 128)
    (hrad : spacing / 16 ≤ (radius : ℝ) ∧ (radius : ℝ) ≤ spacing / 8) :
    WallQueryBounds home flux spacing baseHat stepHat radius := by
  have hsep := fluxInterval_separates_flip flux base spacing hs (fun x => by
    have hx := hmodel x
    linarith only [hx, hs])
  refine ⟨?_, coherent_wall_upper_bound home flux base spacing baseHat stepHat radius hmodel hcal hrad, ?_, ?_⟩
  · intro x
    obtain ⟨hinterval, hreads⟩ := classicalWallScan_spec baseHat stepHat radius x
    rw [hinterval]
    exact ⟨calibratedInterval_valid flux base spacing baseHat stepHat radius hmodel hcal hrad x, hreads⟩
  · intro S _ program hsuccess x
    exact randomized_read_lower_bound program _ hsep hsuccess x
  · intro W _ ops initial readout hunit hsuccess
    exact coherent_read_lower_bound ops initial readout _ hunit hsep hsuccess

end QuantumFluidAdvantage.WallFluxQuantumWeightConstruction
