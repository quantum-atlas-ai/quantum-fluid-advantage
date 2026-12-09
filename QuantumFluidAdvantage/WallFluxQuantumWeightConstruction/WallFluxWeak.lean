module

public import QuantumFluidAdvantage.WallFluxQuantumWeightConstruction.WallFluxQuery
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Weak window flux and the fixed-time comparison

The weak flux is obtained by testing with a lift of the wall weight. A
harmonic lift removes the interior energy term. The resulting heat-state
pairing is related to the distribution of first absorption through the
killed-process conditional payoff law.
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory
open scoped InnerProductSpace

namespace QuantumFluidAdvantage.WallFluxQuantumWeightConstruction

/-- Weighted first-hit payoff restricted to trajectories still alive at time t. -/
@[expose] public noncomputable def survivorReward {Ω : Type*}
    (hit reward : Ω → ℝ) (t : ℝ) : Ω → ℝ :=
  Set.indicator {ω | t < hit ω} reward

/-- The distribution of weighted absorption in the open-left, closed-right window. -/
@[expose] public noncomputable def absorptionWindow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (hit reward : Ω → ℝ) (a b : ℝ) : ℝ :=
  ∫ ω, Set.indicator {ω | a < hit ω ∧ hit ω ≤ b} reward ω ∂μ

/-- Subtracting the two survivor payoffs counts precisely the weighted first
hits in the window, with no atomlessness assumption at either endpoint. -/
public theorem survivor_sub_eq_absorption {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (hit reward : Ω → ℝ) (a b : ℝ)
    (hm : Measurable hit) (hr : Integrable reward μ) (hab : a ≤ b) :
    (∫ ω, survivorReward hit reward a ω ∂μ) -
      (∫ ω, survivorReward hit reward b ω ∂μ) =
      absorptionWindow μ hit reward a b := by
  have hInt (t : ℝ) : Integrable (survivorReward hit reward t) μ :=
    hr.indicator (measurableSet_lt measurable_const hm)
  rw [← integral_sub (hInt a) (hInt b)]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hb : b < hit ω
  · have ha : a < hit ω := hab.trans_lt hb
    simp [survivorReward, Set.indicator, ha, hb, not_le.mpr hb]
  · have hh : hit ω ≤ b := le_of_not_gt hb
    by_cases ha : a < hit ω <;> simp [survivorReward, Set.indicator, ha, hb, hh]

/-- Weak flux tested by a wall lift. The energy term pairs the integrated heat
state with the lift, using the same conductivity form as the heat evolution. -/
@[expose] public noncomputable def weakWindowFlux {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (lift atStart atEnd : H) (energy : ℝ) (a b : ℝ) : ℝ :=
  (⟪atStart, lift⟫_ℝ - ⟪atEnd, lift⟫_ℝ - energy) / (b - a)

/-- For symmetric killed evolution with the survivor payoff law, the weak
harmonic-lift flux is the absorption-window reward divided by its duration.
The evolution acts on the supplied initial state; the harmonicity hypothesis
is tested only on the zero-trace subspace. -/
public theorem weakWindowFlux_eq_absorption {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (μ : Measure Ω) (hit reward : Ω → ℝ) (heat : ℝ → H → H)
    (energy : H → H → ℝ) (zeroTrace : Set H)
    (initial lift integrated : H) (a b : ℝ) (hab : a ≤ b)
    (hm : Measurable hit) (hr : Integrable reward μ)
    (hintegrated : integrated ∈ zeroTrace)
    (hharmonic : ∀ v ∈ zeroTrace, energy v lift = 0)
    (hsymm : ∀ t, ⟪heat t initial, lift⟫_ℝ = ⟪initial, heat t lift⟫_ℝ)
    (hpayoff : ∀ t, ⟪initial, heat t lift⟫_ℝ = ∫ ω, survivorReward hit reward t ω ∂μ) :
    weakWindowFlux lift (heat a initial) (heat b initial) (energy integrated lift) a b =
      absorptionWindow μ hit reward a b / (b - a) := by
  unfold weakWindowFlux
  rw [hharmonic integrated hintegrated, sub_zero, hsymm a, hsymm b, hpayoff a, hpayoff b,
    survivor_sub_eq_absorption μ hit reward a b hm hr hab]

/-- Switching from an arbitrary wall lift to the backward adjoint in the
difference equation gives the actual conductivity contribution. The forward
equation is tested on their zero-trace difference. -/
public theorem weak_adjoint_test_transfer {V : Type*} [AddCommGroup V] [Module ℝ V]
    (baselineResidual perturbation : V →ₗ[ℝ] ℝ) (zeroTrace : Submodule ℝ V)
    (lift adjoint : V) (htrace : adjoint - lift ∈ zeroTrace)
    (hforward : ∀ v ∈ zeroTrace, baselineResidual v + perturbation v = 0)
    (hback : baselineResidual adjoint = 0) :
    -(baselineResidual lift + perturbation lift) = -perturbation adjoint := by
  have h := hforward _ htrace
  rw [map_sub, map_sub, hback] at h
  linarith only [h]

/-- A weak energy test with zero initial error bounds the nonlinear adjoint
remainder. The conductivity perturbation is an actual bounded linear map on
the gradient space; the operator norm bounds its action on both gradients. -/
public theorem wall_adjoint_quadratic_remainder {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (perturb : H →L[ℝ] H) (reference errorGradient adjoint : H)
    (coercivity endpointEnergy : ℝ) (hc : 0 < coercivity) (he : 0 ≤ endpointEnergy)
    (hweak : endpointEnergy + coercivity * ‖errorGradient‖^2 ≤
      -⟪perturb reference, errorGradient⟫_ℝ) :
    |(-⟪perturb (reference + errorGradient), adjoint⟫_ℝ) -
       (-⟪perturb reference, adjoint⟫_ℝ)| ≤
      ‖perturb‖^2 / coercivity * ‖reference‖ * ‖adjoint‖ := by
  have htest := (neg_le_abs _).trans (abs_real_inner_le_norm (perturb reference) errorGradient)
  have htest' := htest.trans (mul_le_mul_of_nonneg_right (perturb.le_opNorm reference) (norm_nonneg _))
  have hgrad : ‖errorGradient‖ ≤ ‖perturb‖ * ‖reference‖ / coercivity := by
    by_cases hz : ‖errorGradient‖ = 0
    · rw [hz]
      positivity
    · apply (le_div_iff₀ hc).2
      apply (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (fun h => hz h.symm))).mp
      nlinarith only [hweak, he, htest']
  rw [map_add, inner_add_left]
  have hcancel : - (⟪perturb reference, adjoint⟫_ℝ + ⟪perturb errorGradient, adjoint⟫_ℝ) -
      -⟪perturb reference, adjoint⟫_ℝ = -⟪perturb errorGradient, adjoint⟫_ℝ := by ring
  rw [hcancel, abs_neg]
  calc
    _ ≤ ‖perturb errorGradient‖ * ‖adjoint‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖perturb‖ * (‖perturb‖ * ‖reference‖ / coercivity)) * ‖adjoint‖ :=
      mul_le_mul_of_nonneg_right
        ((perturb.le_opNorm _).trans (mul_le_mul_of_nonneg_left hgrad (norm_nonneg _)))
        (norm_nonneg _)
    _ = _ := by ring

/-- The unknown conductivity perturbation acts by the public background plus
the sum of the operators on the cells whose material bits are set. -/
@[expose] public noncomputable def wallPatchPerturbation {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (background : H →L[ℝ] H) (patch : Fin n → H →L[ℝ] H) (bits : Fin n → Bool) :
    H →L[ℝ] H :=
  background + ∑ i ∈ Finset.univ.filter (fun i => bits i = true), patch i

/-- The fixed-time affine comparison holds simultaneously on the whole material
cube. Local response variation paid at scale 1/(64n) and the background plus
energy remainder paid at scale 1/32 yield the 3/64 model error. -/
public theorem wall_fixedTime_patch_comparison {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (background : H →L[ℝ] H) (patch : Fin n → H →L[ℝ] H)
    (reference adjoint : H) (errorGradient : (Fin n → Bool) → H)
    (flux endpointEnergy : (Fin n → Bool) → ℝ) (base spacing coercivity : ℝ)
    (hn : 0 < n) (hs : 0 < spacing) (hc : 0 < coercivity)
    (henergy : ∀ x, 0 ≤ endpointEnergy x)
    (hweak : ∀ x, endpointEnergy x + coercivity * ‖errorGradient x‖^2 ≤
      -⟪wallPatchPerturbation background patch x reference, errorGradient x⟫_ℝ)
    (hchange : ∀ x, flux x - base =
      -⟪wallPatchPerturbation background patch x (reference + errorGradient x), adjoint⟫_ℝ)
    (hpatch : ∀ i, |-⟪patch i reference, adjoint⟫_ℝ - spacing| ≤ spacing / (64 * (n : ℝ)))
    (hrem : ∀ x, ‖wallPatchPerturbation background patch x‖^2 / coercivity * ‖reference‖ *
      ‖adjoint‖ + |⟪background reference, adjoint⟫_ℝ| ≤ spacing / 32) :
    ∀ x, |flux x - (base + (materialCount x : ℝ) * spacing)| ≤ 3 * spacing / 64 := by
  intro x
  let cells := Finset.univ.filter fun i : Fin n => x i = true
  let op := wallPatchPerturbation background patch x
  let response := fun i : Fin n => -⟪patch i reference, adjoint⟫_ℝ
  have hlin : -⟪op reference, adjoint⟫_ℝ =
      -⟪background reference, adjoint⟫_ℝ + ∑ i ∈ cells, response i := by
    change -⟪(background + ∑ i ∈ cells, patch i) reference, adjoint⟫_ℝ = _
    rw [add_apply, sum_apply, inner_add_left, sum_inner,
      Finset.sum_neg_distrib]
    ring
  have htest := wall_adjoint_quadratic_remainder op reference (errorGradient x) adjoint
    coercivity (endpointEnergy x) hc (henergy x) (hweak x)
  have htotal : |flux x - base - ∑ i ∈ cells, (1 : ℝ) * response i| ≤ spacing / 32 := by
    simp only [one_mul]
    rw [hchange]
    change |-⟪op (reference + errorGradient x), adjoint⟫_ℝ - ∑ i ∈ cells, response i| ≤ _
    have he : -⟪op (reference + errorGradient x), adjoint⟫_ℝ - ∑ i ∈ cells, response i =
        (-⟪op (reference + errorGradient x), adjoint⟫_ℝ - -⟪op reference, adjoint⟫_ℝ) +
          -⟪background reference, adjoint⟫_ℝ := by rw [hlin]; ring
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add htest (le_of_eq (abs_neg _))).trans (hrem x))
  have hcard : cells.card ≤ n := (Finset.card_filter_le _ _).trans (le_of_eq (by simp))
  have hcn : (cells.card : ℝ) ≤ n := by exact_mod_cast hcard
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm : spacing / (64 * (n : ℝ)) * (cells.card : ℝ) ≤ spacing / 64 := by
    calc
      _ ≤ spacing / (64 * (n : ℝ)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hcn (by positivity)
      _ = _ := by
        field_simp [hnr.ne']
  have h := wall_fixed_time_linearization cells (fun _ => 1) response (flux x) base spacing
    (spacing / (64 * (n : ℝ))) (spacing / 32) (fun _ _ => zero_le_one)
    (fun i _ => hpatch i) htotal
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  change |flux x - (base + (cells.card : ℝ) * spacing)| ≤ _
  rw [mul_comm _ spacing]
  linarith only [h, hm]

end QuantumFluidAdvantage.WallFluxQuantumWeightConstruction
