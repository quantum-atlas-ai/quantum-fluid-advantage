module

import QuantumFluidAdvantage.WallFluxQuantumWeightConstruction.WallFluxCertificate
import Lean.Util.CollectAxioms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

open QuantumFluidAdvantage.WallFluxQuantumWeightConstruction
open scoped BigOperators InnerProductSpace
open MeasureTheory

example : ∀ (baseline spacing j₁ j₂ lo hi : ℝ) (w₁ w₂ : ℕ),
    0 < spacing →
    |j₁ - (baseline + (w₁ : ℝ) * spacing)| ≤ spacing / 8 →
    |j₂ - (baseline + (w₂ : ℝ) * spacing)| ≤ spacing / 8 →
    (lo ≤ j₁ ∧ j₁ ≤ hi) → (lo ≤ j₂ ∧ j₂ ≤ hi) →
    hi - lo ≤ spacing / 4 → w₁ = w₂ :=
  count_identified_by_interval

-- At spacing 8, check both closed interval endpoints and both maximal errors.
example (count : ℕ) (h : |(18 : ℝ) - (1 + (count : ℝ) * 8)| ≤ 8 / 8) :
    count = 2 := by
  refine count_identified_by_interval 1 8 18 16 16 18 count 2 ?_ h ?_ ?_ ?_ ?_ <;> norm_num

run_cmd
  for axiomName in (← Lean.collectAxioms ``count_identified_by_interval) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
      throwError "Unexpected axiom {axiomName} in count_identified_by_interval."

#print axioms count_identified_by_interval

example {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (j j0 slope localError nonlinearError : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, |x i - slope| ≤ localError)
    (hJ : |j - j0 - ∑ i ∈ s, w i * x i| ≤ nonlinearError) :
    |j - (j0 + slope * ∑ i ∈ s, w i)| ≤
      nonlinearError + localError * ∑ i ∈ s, w i :=
  wall_fixed_time_linearization s w x j j0 slope localError nonlinearError hw hx hJ

example {ι : Type*} (s : Finset ι) (mass decay : ι → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (hm : ∀ i ∈ s, 0 ≤ mass i)
    (hdec : ∀ i ∈ s, decay i ≤ q) (ht : ∑ i ∈ s, mass i ≤ 1) :
    ∑ i ∈ s, mass i * decay i ≤ q :=
  wall_spectral_tail s mass decay q hq hm hdec ht

-- Compose the fixed-time response estimate with recovery of the exact material count.
example {ι : Type*} (cells : Finset ι) (response : ι → ℝ)
    (j jOther baseline spacing localError nonlinearError lower upper : ℝ) (other : ℕ)
    (hSpacing : 0 < spacing)
    (hLocal : ∀ i ∈ cells, |response i - spacing| ≤ localError)
    (hResponse : |j - baseline - ∑ i ∈ cells, (1 : ℝ) * response i| ≤ nonlinearError)
    (hBudget : nonlinearError + localError * (cells.card : ℝ) ≤ spacing / 8)
    (hOther : |jOther - (baseline + (other : ℝ) * spacing)| ≤ spacing / 8)
    (hInterval : lower ≤ j ∧ j ≤ upper) (hOtherInterval : lower ≤ jOther ∧ jOther ≤ upper)
    (hWidth : upper - lower ≤ spacing / 4) :
    cells.card = other := by
  have hLinear := wall_fixed_time_linearization cells (fun _ => 1) response
    j baseline spacing localError nonlinearError (fun _ _ => zero_le_one) hLocal hResponse
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hLinear
  rw [mul_comm spacing] at hLinear
  exact count_identified_by_interval baseline spacing j jOther lower upper cells.card other
    hSpacing (hLinear.trans hBudget) hOther hInterval hOtherInterval hWidth

run_cmd
  for decl in [``wall_fixed_time_linearization, ``wall_spectral_tail] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."

#print axioms wall_fixed_time_linearization
#print axioms wall_spectral_tail

-- A narrow certificate for every material input forces a full read sequence
-- even when the actual input has no perturbed cells.
example (certify : MaterialReadTree 3 (ℝ × ℝ))
    (h : ∀ bits,
      let interval := (certify.run bits).1
      let flux := (16 : ℝ) + (materialCount bits : ℝ) * 8 + 1
      interval.1 ≤ flux ∧ flux ≤ interval.2 ∧ interval.2 - interval.1 ≤ 2) :
    3 ≤ (certify.run (fun _ => false)).2.length := by
  apply wall_interval_read_lower_bound certify
    (fun bits => (16 : ℝ) + (materialCount bits : ℝ) * 8 + 1) 16 8
  · norm_num
  · intro bits
    have he : ((16 : ℝ) + (materialCount bits : ℝ) * 8 + 1) -
        (16 + (materialCount bits : ℝ) * 8) = 1 := by linarith
    rw [he]
    norm_num
  · norm_num at h ⊢
    exact h

example :
    materialScan (fun (i : Fin 3) => decide (i ≠ 1)) (List.finRange 3) 0 =
      (2, [0, 1, 2]) := by decide +kernel

example (bits : Fin 3 → Bool) :
    (materialScan bits (List.finRange 3) 0).1 = materialCount bits ∧
    (materialScan bits (List.finRange 3) 0).2.length = 3 :=
  material_full_scan bits

run_cmd
  for decl in [``MaterialReadTree, ``MaterialReadTree.run, ``materialCount,
      ``wall_interval_read_lower_bound, ``materialScan, ``materialScan_eq, ``material_full_scan] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."

#print axioms wall_interval_read_lower_bound
#print axioms material_full_scan


/-- The weak PDE interface, the fixed-time comparison and both complexity
bounds are consumed over the same material cube. -/
private theorem fixed_time_wall_family_consumer {n : ℕ} {H Ω : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (home : Fin n) (μ : (Fin n → Bool) → Measure Ω)
    (hit reward : (Fin n → Bool) → Ω → ℝ) (heat : (Fin n → Bool) → ℝ → H → H)
    (energy : (Fin n → Bool) → H → H → ℝ) (zeroTrace : Set H)
    (initial : H) (lift integrated : (Fin n → Bool) → H) (a b : ℝ) (hab : a ≤ b)
    (hm : ∀ x, Measurable (hit x)) (hr : ∀ x, Integrable (reward x) (μ x))
    (htest : ∀ x, integrated x ∈ zeroTrace)
    (hharm : ∀ x v, v ∈ zeroTrace → energy x v (lift x) = 0)
    (hsymm : ∀ x t, ⟪heat x t initial, lift x⟫_ℝ = ⟪initial, heat x t (lift x)⟫_ℝ)
    (hpayoff : ∀ x t, ⟪initial, heat x t (lift x)⟫_ℝ =
      ∫ ω, (if t < hit x ω then reward x ω else 0) ∂(μ x))
    (background : H →L[ℝ] H) (patch : Fin n → H →L[ℝ] H)
    (reference adjoint : H) (errorGradient : (Fin n → Bool) → H)
    (endpointEnergy : (Fin n → Bool) → ℝ) (base spacing coercivity : ℝ)
    (hs : 0 < spacing) (hc : 0 < coercivity)
    (henergy : ∀ x, 0 ≤ endpointEnergy x)
    (hweak : ∀ x, endpointEnergy x + coercivity * ‖errorGradient x‖^2 ≤
      -⟪wallPatchPerturbation background patch x reference, errorGradient x⟫_ℝ)
    (hchange : ∀ x, weakWindowFlux (lift x) (heat x a initial) (heat x b initial)
      (energy x (integrated x) (lift x)) a b - base =
        -⟪wallPatchPerturbation background patch x (reference + errorGradient x), adjoint⟫_ℝ)
    (hpatch : ∀ i, |-⟪patch i reference, adjoint⟫_ℝ - spacing| ≤ spacing / (64 * (n : ℝ)))
    (hrem : ∀ x, ‖wallPatchPerturbation background patch x‖^2 / coercivity * ‖reference‖ *
      ‖adjoint‖ + |⟪background reference, adjoint⟫_ℝ| ≤ spacing / 32)
    (baseHat stepHat radius : ℚ)
    (hcal : |base - (baseHat : ℝ)| + (n : ℝ) * |spacing - (stepHat : ℝ)| ≤ spacing / 128)
    (hrad : spacing / 16 ≤ (radius : ℝ) ∧ (radius : ℝ) ≤ spacing / 8) :
    let flux := fun x => weakWindowFlux (lift x) (heat x a initial) (heat x b initial)
      (energy x (integrated x) (lift x)) a b
    (∀ x, flux x = (∫ ω, (if a < hit x ω ∧ hit x ω ≤ b then reward x ω else 0) ∂(μ x)) /
      (b - a)) ∧
    WallQueryBounds home flux spacing baseHat stepHat radius := by
  intro flux
  constructor
  · intro x
    have h := weakWindowFlux_eq_absorption (μ x) (hit x) (reward x) (heat x) (energy x)
      zeroTrace initial (lift x) (integrated x) a b hab (hm x) (hr x) (htest x) (hharm x)
      (hsymm x) (by
        intro t
        simpa only [survivorReward, Set.indicator, Set.mem_ofPred_eq] using hpayoff x t)
    change weakWindowFlux (lift x) (heat x a initial) (heat x b initial)
      (energy x (integrated x) (lift x)) a b = _
    rw [h, absorptionWindow]
    congr 1
    apply integral_congr_ae
    filter_upwards with ω
    by_cases hx : a < hit x ω ∧ hit x ω ≤ b <;> simp [Set.indicator, hx]
  · have hmodel := wall_fixedTime_patch_comparison background patch reference adjoint errorGradient
      flux endpointEnergy base spacing coercivity (Nat.zero_lt_of_lt home.isLt) hs hc
      henergy hweak hchange hpatch hrem
    exact wall_uniform_query_bounds home flux base spacing baseHat stepHat radius hs hmodel hcal hrad

-- An atom at the right endpoint is counted, while an atom at the left is excluded.
example :
    absorptionWindow (Measure.dirac (2 : ℝ)) id (fun _ => 3) 1 2 = 3 ∧
    absorptionWindow (Measure.dirac (1 : ℝ)) id (fun _ => 3) 1 2 = 0 := by
  norm_num [absorptionWindow, MeasureTheory.integral_dirac, Set.indicator]

-- The complete classical execution uses genuine oracle bits to form the output.
example : classicalWallScan 16 8 1 (fun i : Fin 3 => decide (i = 1)) =
    ((23, 25), [0, 1, 2]) := by decide +kernel

-- The same coherent tape and calibration succeed on every three-bit input.
example (bits : Fin 3 → Bool) :
    outputMass (coherentRun bits (cacheBasis (0 : Fin 3) (fun _ => false))
      (coherentScanTape 0 (List.finRange 3)))
      (fun _ cache =>
        ValidFluxInterval (16 + (materialCount bits : ℝ) * 8 + 1 / 4) 8
          (calibratedInterval 16 8 1 cache)) = 1 := by
  have hall := coherent_wall_upper_bound (0 : Fin 3)
    (fun x => (16 : ℝ) + (materialCount x : ℝ) * 8 + 1 / 4) 16 8 16 8 1
    (by
      intro x
      rw [show (16 : ℝ) + (materialCount x : ℝ) * 8 + 1 / 4 -
        (16 + (materialCount x : ℝ) * 8) = 1 / 4 by ring]
      norm_num)
    (by norm_num) (by norm_num)
  exact hall.2.2 bits

run_cmd
  let names := [``flipMaterial, ``flipMaterialEquiv, ``materialCount_flip_ne,
    ``ValidFluxInterval, ``fluxInterval_separates_flip, ``successfulSeeds, ``randomized_read_lower_bound,
    ``survivorReward, ``absorptionWindow, ``survivor_sub_eq_absorption, ``weakWindowFlux,
    ``weakWindowFlux_eq_absorption, ``weak_adjoint_test_transfer, ``wall_adjoint_quadratic_remainder,
    ``wallPatchPerturbation, ``wall_fixedTime_patch_comparison,
    ``Amplitudes, ``addressMass, ``stateMass, ``addressDistance, ``stateDistance, ``SharedGate,
    ``CoherentOperation, ``CoherentOperation.step, ``CoherentOperation.isRead, ``coherentRun,
    ``outputMass, ``coherent_step_mass, ``coherent_read_distance_step, ``cubeDistance,
    ``coherentRun_cube_bound, ``coherentRun_mass, ``coherent_output_separation, ``coherent_read_lower_bound,
    ``readCacheBit, ``cacheBasis, ``addressGate, ``coherentScanTape, ``coherentScanTape_counts,
    ``coherentScanTape_cache, ``coherentFullScan_cache, ``cacheBasis_accept, ``intervalOfCount,
    ``calibratedInterval, ``classicalWallScan, ``classicalWallScan_spec, ``calibratedInterval_valid,
    ``coherent_wall_upper_bound, ``WallQueryBounds, ``wall_uniform_query_bounds,
    ``run_eq_of_trace_agreement, ``fixed_time_wall_family_consumer]
  for decl in names do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
  Lean.logInfo m!"Wall query and weak-flux audit passed for {names.length} declarations."
