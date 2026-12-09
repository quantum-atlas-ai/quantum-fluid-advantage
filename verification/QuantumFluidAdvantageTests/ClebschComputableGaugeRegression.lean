import Qatlib.Concepts.EffectiveGauge.RationalFlow.SourceConnectionSampling
import Qatlib.Concepts.EffectiveGauge.RationalFlow.CoefficientSampling
import Qatlib.Concepts.EffectiveGauge.TorusFourier.FourierModeApproximation
import QuantumFluidAdvantage.ClebschComputableGauge
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Qatlib.Concepts.EffectiveGauge.HopfAtlas
open Qatlib.Concepts.EffectiveGauge.RationalFlow
open Qatlib.Concepts.EffectiveGauge.TorusFourier
open Qatlib.Concepts.EffectiveGauge.SpectralH1
open Qatlib.Concepts.EffectiveGauge.CodedFloor
open Qatlib.Concepts.EffectiveGauge.RawMachine
open QuantumAlgorithmOpenQuestion.OpenQuestions.ClebschComputableGauge

/-!
Independent literal contracts for the native model, derivative law, initial
charts, conditional ODE propagation and actual finite spectral formula.
No test declares the full computable-gauge problem solved.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion ContDiff


namespace QuantumFluidAdvantageTests.ClebschComputableGauge

private def expectedAxis : Quaternion ℝ := ⟨0,1,0,0⟩
private def expectedSpinVector (v : EuclideanSpace ℝ (Fin 3)) : Quaternion ℝ := ⟨0,v 0,v 1,v 2⟩

example : iAxis=expectedAxis := rfl

-- The smooth order must not silently become the analytic `omega` order.
example (s : EuclideanSpace ℝ (Fin 3) → ℍ) :
    IsSmoothSpin s ↔ ContDiff ℝ ∞ s ∧ ∀ x, (s x).re=0 ∧ ‖s x‖=1 := Iff.rfl

-- The constant-collar condition is restricted to the fundamental cube.
example (s : EuclideanSpace ℝ (Fin 3) → ℍ) (eta : ℝ) (sc : ℍ) :
    HasConstantCollar s eta sc ↔
      ∀ x, (∀ j, 0 ≤ x j ∧ x j ≤ 2*Real.pi) →
        (∃ j, x j ≤ eta ∨ 2*Real.pi-eta ≤ x j) → s x=sc := Iff.rfl

example (v : EuclideanSpace ℝ (Fin 3)) :
    spinOfVector v = (⟨0,v 0,v 1,v 2⟩ : ℍ) := rfl

example (v : EuclideanSpace ℝ (Fin 3)) : ‖spinOfVector v‖=‖v‖ := spinOfVector_norm v

example (s : ℝ → EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hs : HasDerivAt s v t) :
    HasDerivAt (fun u => expectedSpinVector (s u)) (expectedSpinVector v) t :=
  spinOfVector_hasDerivAt hs

example (q : ℝ → ℍ) (theta : ℝ → ℝ) (v : ℍ) (a t : ℝ)
    (hq : HasDerivAt q v t) (ht : HasDerivAt theta a t) :
    inner ℝ (expectedAxis*(phase (theta t)*q t))
      (deriv (fun u => phase (theta u)*q u) t) =
    inner ℝ (expectedAxis*q t) (deriv q t)+a*‖q t‖^2 := by
  simpa only [curveConnection, connectionValue, iAxis, expectedAxis,
    Quaternion.normSq_eq_norm_mul_self, pow_two] using curve_connection_gauge hq ht

example (q : EuclideanSpace ℝ (Fin 3) → ℍ)
    (theta : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (hq : DifferentiableAt ℝ q x) (ht : DifferentiableAt ℝ theta x) (j : Fin 3) :
    inner ℝ (expectedAxis*(phase (theta x)*q x))
      (fderiv ℝ (fun y => phase (theta y)*q y) x (EuclideanSpace.single j 1)) =
    inner ℝ (expectedAxis*q x) (fderiv ℝ q x (EuclideanSpace.single j 1))+
      fderiv ℝ theta x (EuclideanSpace.single j 1)*‖q x‖^2 := by
  simpa only [connection, spatialPartial, connectionValue, iAxis, expectedAxis,
    Quaternion.normSq_eq_norm_mul_self, pow_two] using connection_gauge hq ht j

example (q : EuclideanSpace ℝ (Fin 3) → ℍ)
    (theta : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (hq : DifferentiableAt ℝ q x) (ht : DifferentiableAt ℝ theta x) (hu : ‖q x‖=1)
    (hbar : ℝ) (j : Fin 3) :
    hbar*inner ℝ (expectedAxis*(phase (theta x)*q x))
      (fderiv ℝ (fun y => phase (theta y)*q y) x (EuclideanSpace.single j 1)) =
    hbar*inner ℝ (expectedAxis*q x)
      (fderiv ℝ q x (EuclideanSpace.single j 1))+
      hbar*fderiv ℝ theta x (EuclideanSpace.single j 1) := by
  change velocity hbar (fun y => phase (theta y)*q y) x j = velocity hbar q x j+_
  exact velocity_gauge_unit hq ht hu hbar j

example (s : ℍ) (hr : s.re=0) (hn : ‖s‖=1) (hc : -(1/2 : ℝ)<s.imI) :
    ‖northSeed s‖=1 ∧ star (northSeed s)*expectedAxis*northSeed s=s ∧
      (1/2 : ℝ)<(northSeed s).re :=
  ⟨northSeed_norm s hr hn hc, northSeed_hopf s hr hn hc, northSeed_margin s hc⟩

example (s : ℍ) (hr : s.re=0) (hn : ‖s‖=1) (hc : s.imI<(1/2 : ℝ)) :
    ‖southSeed s‖=1 ∧ star (southSeed s)*expectedAxis*southSeed s=s ∧
      (1/2 : ℝ)<(southSeed s).imJ :=
  ⟨southSeed_norm s hr hn hc, southSeed_hopf s hr hn hc, southSeed_margin s hc⟩

example (n : Fin 3 → ℤ) (q0 : ℍ) (hq : ‖q0‖=1)
    (hbar : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    hbar*inner ℝ (expectedAxis*windingLift n q0 x)
      (fderiv ℝ (windingLift n q0) x (EuclideanSpace.single j 1)) = hbar*(n j : ℝ) := by
  change velocity hbar (windingLift n q0) x j = _
  exact windingLift_velocity n q0 hq hbar x j

example (n : Fin 3 → ℤ) (q0 : ℍ) (x : EuclideanSpace ℝ (Fin 3)) (m : Fin 3 → ℤ) :
    windingLift n q0 (x+WithLp.toLp 2 (fun j => 2*Real.pi*(m j : ℝ))) = windingLift n q0 x :=
  windingLift_periodic n q0 x m

example (n : Fin 3 → ℤ) (q0 : ℍ) (hq : ‖q0‖=1) (hbar : ℝ) :
    ∀ x, divergence (velocity hbar (windingLift n q0)) x=0 :=
  windingLift_physical_divergence n q0 hq hbar

example (n : Fin 3 → ℤ) (q0 : ℍ) (hq : ‖q0‖=1)
    (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    (∫ t in (0 : ℝ)..(2*Real.pi),
      inner ℝ (expectedAxis*windingLift n q0 (x+t • EuclideanSpace.single j 1))
        (fderiv ℝ (windingLift n q0) (x+t • EuclideanSpace.single j 1)
          (EuclideanSpace.single j 1))) = (2*Real.pi)*(n j : ℝ) :=
  windingLift_connection_period n q0 hq x j

-- Full literal conditional ODE signature: only the initial q is assumed unit.
example (s ds q : ℝ → ℍ) (a b M : ℝ)
    (hs : ∀ t, HasDerivAt s (ds t) t) (hr : ∀ t, (s t).re=0) (hn : ∀ t, ‖s t‖=1)
    (hb : ∀ t ∈ Set.Ico a b, ‖ds t‖ ≤ M)
    (hc : ContinuousOn q (Set.Icc a b))
    (hq : ∀ t ∈ Set.Ico a b,
      HasDerivWithinAt q (q t*((-1/2 : ℝ) • (s t*ds t))) (Set.Ici t) t)
    (h0 : ‖q a‖=1) (hcompat : star (q a)*expectedAxis*q a=s a) :
    ∀ t ∈ Set.Icc a b, ‖q t‖=1 ∧ star (q t)*expectedAxis*q t=s t :=
  horizontal_transport hs hr hn hb hc hq h0 hcompat

example (N : ℕ) (c : Fin (N+1) → ℝ) : spectralPhase N c 0=0 := spectralPhase_zero N c

example (N : ℕ) (c : Fin (N+1) → ℝ) :
    ContDiff ℝ ∞ (spectralPhase N c) ∧ IsPeriodicField (spectralPhase N c) :=
  ⟨contDiff_spectralPhase N c, spectralPhase_periodic N c⟩

example (N : ℕ) (c : Fin (N+1) → ℝ) (r : EuclideanSpace ℝ (Fin 3) → ℍ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    star (spectralLift N c r x)*expectedAxis*spectralLift N c r x =
      star (r x)*expectedAxis*r x := spectralLift_hopf N c r x

-- A distinct two-entry table checks the half factor, index and mode weights.
example : spectralPhase 1 (fun k => if k=0 then (1/4 : ℝ) else 1/8)
    (WithLp.toLp 2 (fun j : Fin 3 => if j=1 then 3*Real.pi/2 else Real.pi)) = -(7/768 : ℝ) := by
  have h : 3*Real.pi/2-Real.pi=Real.pi/2 := by ring
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [spectralPhase, modeWeight, Fin.sum_univ_succ, h, h21]

private def seed : ℍ := ⟨3/5,0,4/5,0⟩
private def signedWindings : Fin 3 → ℤ := ![-2,1,0]

private theorem seed_norm : ‖seed‖=1 := by
  apply (normSq_eq_one_iff _).mp
  norm_num [seed, Quaternion.normSq_def']

example (hbar : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    velocity hbar (windingLift signedWindings seed) x 0 = -2*hbar := by
  rw [windingLift_velocity signedWindings seed seed_norm]
  norm_num [signedWindings]
  ring

-- The solution is existential output; only source data and an initial point are inputs.
example (s ds : ℝ → ℍ) (a b : ℝ) (hab : a ≤ b)
    (hs : ∀ t, HasDerivAt s (ds t) t) (hr : ∀ t, (s t).re=0) (hn : ∀ t, ‖s t‖=1)
    (hc : ContinuousOn ds (Set.Icc a b)) (M : NNReal)
    (hb : ∀ t ∈ Set.Icc a b, ‖ds t‖ ≤ M) (q₀ : ℍ) (h₀ : ‖q₀‖=1)
    (hcompat : star q₀*expectedAxis*q₀=s a) :
    ∃ q : ℝ → ℍ, q a=q₀ ∧ ContinuousOn q (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b,
        HasDerivWithinAt q (q t*((-1/2 : ℝ) • (s t*ds t))) (Set.Icc a b) t) ∧
      ∀ t ∈ Set.Icc a b, ‖q t‖=1 ∧ star (q t)*expectedAxis*q t=s t :=
  horizontal_transport_exists hab hs hr hn hc M hb q₀ h₀ hcompat

-- Original three-component source, no supplied lift point or derivative bound.
example (v : ℝ → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ t, ‖v t‖=1) (a b : ℝ) (hab : a ≤ b) :
    ∃ q : ℝ → ℍ, ContinuousOn q (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, HasDerivWithinAt q
        (q t*((-1/2 : ℝ) • (expectedSpinVector (v t)*deriv (fun u => expectedSpinVector (v u)) t)))
        (Set.Icc a b) t) ∧
      (∀ t ∈ Set.Icc a b, ‖q t‖=1 ∧ star (q t)*expectedAxis*q t=expectedSpinVector (v t)) ∧
      ((1/2 : ℝ)<(q a).re ∨ (1/2 : ℝ)<(q a).imJ) := by
  have hs : ContDiff ℝ ∞ (fun t => spinOfVector (v t)) :=
    spinEmbedding.toContinuousLinearMap.contDiff.comp hv
  obtain ⟨q, hqc, hqd, hqh, hqa⟩ := smooth_horizontal_lift_exists hab hs
    (fun _ => rfl) (fun t => (spinOfVector_norm (v t)).trans (hu t))
  exact ⟨q, hqc, hqd, hqh, hqa.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)⟩

-- A full physical-period interval, nonzero coefficient and nontrivial initial point.
example : ∃ q : ℝ → ℍ, q 0=seed ∧ ‖q (2*Real.pi)‖=1 ∧
    HasDerivWithinAt q (q (2*Real.pi)*expectedAxis) (Set.Icc 0 (2*Real.pi)) (2*Real.pi) := by
  have hL : 0 ≤ 2*Real.pi := by positivity
  obtain ⟨q, hqa, _, hqd, hqn⟩ := right_transport_exists hL
    (k := fun _ => expectedAxis) continuousOn_const 1
    (fun _ _ => by change ‖iAxis‖ ≤ (1 : ℝ); rw [norm_iAxis])
    (fun _ _ => rfl) seed seed_norm
  exact ⟨q, hqa, hqn _ ⟨hL, le_rfl⟩, hqd _ ⟨hL, le_rfl⟩⟩

-- The degenerate interval preserves the exact initial point.
example (a : ℝ) : ∃ q : ℝ → ℍ, q a=seed ∧ ‖q a‖=1 := by
  obtain ⟨q, hqa, _, _, hqn⟩ := right_transport_exists (le_refl a)
    (k := fun _ => (0 : ℍ)) continuousOn_const 0 (fun _ _ => by simp)
    (fun _ _ => rfl) seed seed_norm
  exact ⟨q, hqa, hqn _ ⟨le_rfl, le_rfl⟩⟩

-- The order in the relative product and coefficient difference is noncommutative.
example (q r : ℝ → ℍ) (k l : ℍ) (t : ℝ) (S : Set ℝ)
    (hq : HasDerivWithinAt q (q t*k) S t) (hr : HasDerivWithinAt r (r t*l) S t)
    (hk : k.re=0) : HasDerivWithinAt (fun u => r u*star (q u))
      (r t*(l-k)*star (q t)) S t := relative_transport_derivative hq hr hk

example (q r k l : ℝ → ℍ) (a b E : ℝ) (hab : a ≤ b)
    (hk : ContinuousOn k (Set.Icc a b)) (hl : ContinuousOn l (Set.Icc a b))
    (hq : ∀ t ∈ Set.Icc a b, HasDerivWithinAt q (q t*k t) (Set.Icc a b) t)
    (hr : ∀ t ∈ Set.Icc a b, HasDerivWithinAt r (r t*l t) (Set.Icc a b) t)
    (hp : ∀ t ∈ Set.Icc a b, (k t).re=0)
    (hnq : ∀ t ∈ Set.Icc a b, ‖q t‖=1) (hnr : ∀ t ∈ Set.Icc a b, ‖r t‖=1)
    (hinit : r a=q a) (he : ∀ t ∈ Set.Icc a b, ‖l t-k t‖ ≤ E) :
    ‖r b-q b‖ ≤ (b-a)*E := unit_transport_stability hab hk hl hq hr hp hnq hnr hinit he

-- Zero coefficient error gives equality of transported endpoint values.
example (q r k : ℝ → ℍ) (a b : ℝ) (hab : a ≤ b)
    (hk : ContinuousOn k (Set.Icc a b))
    (hq : ∀ t ∈ Set.Icc a b, HasDerivWithinAt q (q t*k t) (Set.Icc a b) t)
    (hr : ∀ t ∈ Set.Icc a b, HasDerivWithinAt r (r t*k t) (Set.Icc a b) t)
    (hp : ∀ t ∈ Set.Icc a b, (k t).re=0)
    (hnq : ∀ t ∈ Set.Icc a b, ‖q t‖=1) (hnr : ∀ t ∈ Set.Icc a b, ‖r t‖=1)
    (hinit : r a=q a) : r b=q b := by
  have h := unit_transport_stability hab hk hk hq hr hp hnq hnr hinit
    (E := 0) (by intro t _; simp)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _)))

-- Genuine additive coefficient perturbation: the linear term has exactly H,
-- the original q on both sides of H, and the final original q on the right.
example (q r k H : ℝ → ℍ) (a b E : ℝ) (hab : a ≤ b)
    (hk : ContinuousOn k (Set.Icc a b)) (hH : ContinuousOn H (Set.Icc a b))
    (hq : ∀ t ∈ Set.Icc a b, HasDerivWithinAt q (q t*k t) (Set.Icc a b) t)
    (hr : ∀ t ∈ Set.Icc a b, HasDerivWithinAt r (r t*(k t+H t)) (Set.Icc a b) t)
    (hp : ∀ t ∈ Set.Icc a b, (k t).re=0)
    (hnq : ∀ t ∈ Set.Icc a b, ‖q t‖=1) (hnr : ∀ t ∈ Set.Icc a b, ‖r t‖=1)
    (hinit : r a=q a) (he : ∀ t ∈ Set.Icc a b, ‖H t‖ ≤ E) :
    ‖r b-q b-(∫ t in a..b, q t*H t*star (q t))*q b‖ ≤ (b-a)^2*E^2 := by
  have h := unit_transport_quadratic_remainder hab hk (hk.add hH) hq hr hp hnq hnr hinit
    (E := E) (by intro t ht; simpa only [Pi.add_apply, add_sub_cancel_left] using he t ht)
  simpa only [Pi.add_apply, add_sub_cancel_left] using h

-- Literal physical interval and original Euclidean-three coefficient norm.
example (K : C(Set.Icc (0 : ℝ) (2*Real.pi), EuclideanSpace ℝ (Fin 3))) :
    ‖coefficientEmbedding K‖=‖K‖ := coefficientEmbedding_norm K

example : pathVolterra (ContinuousMap.const TransportTime seed) transportStart=0 := by
  simp [pathVolterra_apply, extendPath, transportStart]

example : pathVolterra (ContinuousMap.const TransportTime seed)
    ⟨2*Real.pi, le_of_lt physicalPeriod_pos, le_rfl⟩ = (2*Real.pi) • seed := by
  simp [pathVolterra_apply, extendPath]

example : ‖pathVolterra‖ ≤ 2*Real.pi := pathVolterra_norm_le

-- C-infinity is in the full real Banach coefficient-path variable.
example (q₀ : Quaternion ℝ) (h₀ : ‖q₀‖=1) :
    ContDiff ℝ ∞ (pathTransport q₀ h₀ :
      C(Set.Icc (0 : ℝ) (2*Real.pi), EuclideanSpace ℝ (Fin 3)) →
      C(Set.Icc (0 : ℝ) (2*Real.pi), Quaternion ℝ)) := contDiff_pathTransport q₀ h₀

example (K : CoefficientPath) (t : ℝ) (ht : t ∈ Set.Icc 0 (2*Real.pi)) :
    HasDerivWithinAt (fun u => pathTransport seed seed_norm K
        (Set.projIcc 0 (2*Real.pi) physicalPeriod_pos.le u))
      (pathTransport seed seed_norm K ⟨t, ht⟩ *
        expectedSpinVector (K ⟨t, ht⟩)) (Set.Icc 0 (2*Real.pi)) t := by
  have h := pathTransport_hasDerivWithinAt seed seed_norm K t ht
  rw [extendPath_on _ t ht, extendPath_on _ t ht] at h
  unfold extendPath physicalPeriod spinOfVector at h
  unfold expectedSpinVector
  exact h

-- The actual Frechet derivative has the independently expanded integral formula.
example (K : CoefficientPath) : ∃ A : CoefficientPath →L[ℝ] QuaternionPath,
    HasFDerivAt (pathTransport seed seed_norm) A K ∧
    ∀ (H : CoefficientPath) (t : TransportTime), A H t =
      (∫ u in (0 : ℝ)..(t : ℝ),
        extendPath (pathTransport seed seed_norm K) u * expectedSpinVector (extendPath H u) *
          star (extendPath (pathTransport seed seed_norm K) u)) * pathTransport seed seed_norm K t :=
  ⟨pathVariation (pathTransport seed seed_norm K), pathTransport_hasFDerivAt seed seed_norm K,
    pathVariation_apply _⟩

-- A source-generated chart point stays fixed while the coefficient varies.
example (sc : Quaternion ℝ) (hr : sc.re=0) (hn : ‖sc‖=1) (hc : -(1/2 : ℝ)<sc.imI) :
    ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) =>
      pathTransport (northSeed sc) (northSeed_norm sc hr hn hc) (ContinuousMap.const TransportTime v)) := by
  apply (contDiff_pathTransport _ _).comp
  change ContDiff ℝ ∞ (ContinuousLinearMap.const ℝ TransportTime : SpatialPoint → CoefficientPath)
  exact ContinuousLinearMap.contDiff _

-- Joint source smoothness is the input, not smoothness of a pre-given path name.
example (g : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3))
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (sourcePath g hg.continuous :
      EuclideanSpace ℝ (Fin 2) → C(Set.Icc (0 : ℝ) (2*Real.pi), EuclideanSpace ℝ (Fin 3))) :=
  contDiff_sourcePath hg

example (p : TransversePoint) (t : ℝ) :
    sourcePosition (p,t) = WithLp.toLp 2 ![t,p 0,p 1] := rfl

example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ x, ‖v x‖=1) (p : TransversePoint) (t : TransportTime) :
    expectedSpinVector (horizontalCoefficientPaths v hv p t) = (-1/2 : ℝ) •
      (expectedSpinVector (v (sourcePosition (p,t))) *
        fderiv ℝ (fun x => expectedSpinVector (v x)) (sourcePosition (p,t))
          (EuclideanSpace.single 0 1)) := horizontalCoefficientPaths_embed v hv hu p t

example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ x, ‖v x‖=1) (p : TransversePoint) (t : ℝ) (ht : t ∈ Set.Icc 0 (2*Real.pi)) :
    HasDerivWithinAt (extendPath (sourceLiftPaths v hv seed seed_norm p))
      (extendPath (sourceLiftPaths v hv seed seed_norm p) t * ((-1/2 : ℝ) •
        (expectedSpinVector (v (sourcePosition (p,t))) *
          fderiv ℝ (fun x => expectedSpinVector (v x)) (sourcePosition (p,t))
            (EuclideanSpace.single 0 1)))) (Set.Icc 0 (2*Real.pi)) t :=
  sourceLiftPaths_hasDerivWithinAt v hv hu seed seed_norm p t ht

example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ x, ‖v x‖=1) (p : TransversePoint)
    (hi : star seed*expectedAxis*seed=expectedSpinVector (v (sourcePosition (p,0))))
    (t : TransportTime) :
    star (sourceLiftPaths v hv seed seed_norm p t)*expectedAxis*sourceLiftPaths v hv seed seed_norm p t =
      expectedSpinVector (v (sourcePosition (p,t))) := sourceLiftPaths_hopf v hv hu seed seed_norm p hi t

-- A periodic spin's original fundamental-cube collar generates one fixed seed.
-- The unknown lift family is existential output; no lift oracle or smooth path name is supplied.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (sc : SpatialPoint) (hsc : ‖sc‖=1) (hm : -(1/2 : ℝ)<sc 0) (eta : ℝ) (he : 0<eta)
    (hp : IsPeriodicField (fun x => expectedSpinVector (v x)))
    (hc : HasConstantCollar (fun x => expectedSpinVector (v x)) eta (expectedSpinVector sc)) :
    ∃ q : TransversePoint → C(Set.Icc (0 : ℝ) (2*Real.pi), Quaternion ℝ),
      ContDiff ℝ ∞ q ∧ ∀ p t, ‖q p t‖=1 ∧
        star (q p t)*expectedAxis*q p t=expectedSpinVector (v (sourcePosition (p,t))) := by
  let s := spinOfVector sc
  have hsn : ‖s‖=1 := (spinOfVector_norm sc).trans hsc
  have hmargin : -(1/2 : ℝ)<s.imI := hm
  let q₀ := northSeed s
  have h₀ : ‖q₀‖=1 := northSeed_norm s rfl hsn hmargin
  refine ⟨sourceLiftPaths v hv q₀ h₀, contDiff_sourceLiftPaths v hv q₀ h₀, ?_⟩
  intro p t
  refine ⟨pathTransport_unit q₀ h₀ _ t, sourceLiftPaths_hopf v hv hu q₀ h₀ p ?_ t⟩
  change hopf q₀=spinOfVector (v (sourcePosition (p,0)))
  exact (northSeed_hopf s rfl hsn hmargin).trans (collar_initial_face _ hp eta he _ hc p).symm

-- Variable time is a third real parameter in compact currying; the old P2
-- consumers above retain their original complete types.
example (g : (EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3))
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (sourcePathOver g hg.continuous :
      EuclideanSpace ℝ (Fin 2) × ℝ → C(Set.Icc (0 : ℝ) (2*Real.pi), EuclideanSpace ℝ (Fin 3))) :=
  contDiff_sourcePathOver hg

-- The unknown extension is globally C-infinity and agrees on the full closed
-- physical interval, including zero and 2*pi. Nothing is asserted outside it.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1) :
    ∃ Q : TransversePoint × ℝ → Quaternion ℝ, ContDiff ℝ ∞ Q ∧
      ∀ p t (ht : t ∈ Set.Icc 0 (2*Real.pi)),
        Q (p,t)=sourceLiftPaths v hv seed seed_norm p ⟨t,ht⟩ :=
  ⟨sourceLiftExtension v hv seed seed_norm, contDiff_sourceLiftExtension v hv seed seed_norm,
    fun p t ht => sourceLiftExtension_eq v hv hu seed seed_norm p ⟨t,ht⟩⟩

example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1) :
    ContDiffOn ℝ ∞ (fun z : TransversePoint × ℝ =>
      extendPath (sourceLiftPaths v hv seed seed_norm z.1) z.2)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) (2*Real.pi)) := contDiffOn_sourceLiftSpacetime v hv hu seed seed_norm

-- Ordinary native spatial fderiv, with non-strict bounds at both endpoints.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (x : EuclideanSpace ℝ (Fin 3)) (hx : 0 ≤ x 0 ∧ x 0 ≤ 2*Real.pi) :
    fderiv ℝ (sourceLiftSpatialExtension v hv seed seed_norm) x (EuclideanSpace.single 0 1) =
      sourceLiftSpatialExtension v hv seed seed_norm x*((-1/2 : ℝ) •
        (expectedSpinVector (v x)*fderiv ℝ (fun y => expectedSpinVector (v y)) x (EuclideanSpace.single 0 1))) :=
  sourceLiftSpatialExtension_timePartial v hv hu seed seed_norm x hx

example (a b c : ℝ) : sourcePositionInverse (WithLp.toLp 2 ![a,b,c])=(WithLp.toLp 2 ![b,c],a) := rfl

-- The separate scaled-source proof supplies a global smooth unit Hopf lift.
-- This raw lift conclusion contains no periodicity claim.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (sc : SpatialPoint) (hsc : ‖sc‖=1) (hm : -(1/2 : ℝ)<sc 0) (eta : ℝ) (he : 0<eta)
    (hp : IsPeriodicField (fun x => expectedSpinVector (v x)))
    (hc : HasConstantCollar (fun x => expectedSpinVector (v x)) eta (expectedSpinVector sc)) :
    ∃ Q : EuclideanSpace ℝ (Fin 3) → Quaternion ℝ, ContDiff ℝ ∞ Q ∧
      ∀ x, ‖Q x‖=1 ∧ star (Q x)*expectedAxis*Q x=expectedSpinVector (v x) := by
  let s := spinOfVector sc
  have hsn : ‖s‖=1 := (spinOfVector_norm sc).trans hsc
  let q₀ := northSeed s
  have h₀ : ‖q₀‖=1 := northSeed_norm s rfl hsn hm
  have h := sourceLiftSpatialExtension_isSmoothUnitLift v hv hu q₀ h₀ hp eta he s hc
    (northSeed_hopf s rfl hsn hm)
  exact ⟨sourceLiftSpatialExtension v hv q₀ h₀, h.1, h.2⟩

-- A noncommuting initial point detects the orientation of the left phase ratio.
example : fibreRatio (expectedAxis*seed) seed=expectedAxis := by
  change (expectedAxis*seed)*star seed=expectedAxis
  rw [mul_assoc,Quaternion.self_mul_star,(normSq_eq_one_iff seed).mpr seed_norm]
  simp

example (q r : Quaternion ℝ) (hq : ‖q‖=1) (hr : ‖r‖=1)
    (hh : star q*expectedAxis*q=star r*expectedAxis*r) :
    ‖q*star r‖=1 ∧ (q*star r).imJ=0 ∧ (q*star r).imK=0 := fibreRatio_circle q r hq hr hh

-- The primitive has genuine smoothness and reconstructs all real y,
-- retaining the base point rather than silently assuming k(0,z)=1.
example (k : TransversePoint → Quaternion ℝ) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (circleLogPrimitive k) := contDiff_circleLogPrimitive hk

example (k : TransversePoint → Quaternion ℝ) (hk : ContDiff ℝ ∞ k)
    (hc : ∀ p, ‖k p‖=1 ∧ (k p).imJ=0 ∧ (k p).imK=0) (y z : ℝ) :
    phase (circleLogPrimitive k (transversePair (y,z)))*k (transversePair (0,z)) =
      k (transversePair (y,z)) := circleLogPrimitive_reconstruct hk hc y z

private def fullTurnCircle (p : TransversePoint) : ℍ := phase (p 0)

private theorem fullTurnCircle_rate (p : TransversePoint) : circleAngularRate fullTurnCircle p=1 := by
  have hd := (phase_hasDerivAt (p 0)).hasFDerivAt.comp p
    (EuclideanSpace.proj (0 : Fin 2) : TransversePoint →L[ℝ] ℝ).hasFDerivAt
  have he : fderiv ℝ fullTurnCircle p (EuclideanSpace.single 0 1)=iAxis*phase (p 0) := by
    change fderiv ℝ (phase ∘ EuclideanSpace.proj (0 : Fin 2)) p (EuclideanSpace.single 0 1)=_
    rw [hd.fderiv]
    simp
  unfold circleAngularRate
  rw [he]
  change (star (phase (p 0))*(iAxis*phase (p 0))).imI=1
  rw [← mul_assoc,phase_axis]
  rfl

-- Returning to complex phase 1 after a full turn must retain real phase 2*pi.
private theorem fullTurnCircle_primitive :
    circleLogPrimitive fullTurnCircle (transversePair (physicalPeriod,0))=physicalPeriod := by
  change (∫ y in (0 : ℝ)..physicalPeriod, circleAngularRate fullTurnCircle (transversePair (y,0)))=physicalPeriod
  simp only [fullTurnCircle_rate,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]

example : circleLogPrimitive fullTurnCircle (transversePair (2*Real.pi,0))=2*Real.pi :=
  fullTurnCircle_primitive

example : phase (circleLogPrimitive fullTurnCircle (transversePair (physicalPeriod,0)))=1 := by
  rw [fullTurnCircle_primitive]
  ext <;> simp [phase,physicalPeriod,iAxis]

example : circleLogPrimitive fullTurnCircle (transversePair (physicalPeriod,0))≠0 := by
  rw [fullTurnCircle_primitive]
  exact physicalPeriod_pos.ne'

-- Original source and collar data generate the real terminal phase as output.
-- Zero on the entire transverse collar includes the upper-y collar, not just a corner.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (sc : SpatialPoint) (hsc : ‖sc‖=1) (hm : -(1/2 : ℝ)<sc 0) (eta : ℝ) (he : 0<eta)
    (hp : IsPeriodicField (fun x => expectedSpinVector (v x)))
    (hc : HasConstantCollar (fun x => expectedSpinVector (v x)) eta (expectedSpinVector sc)) :
    ∃ (q₀ : Quaternion ℝ) (h₀ : ‖q₀‖=1) (theta : TransversePoint → ℝ),
      q₀=northSeed (expectedSpinVector sc) ∧ ContDiff ℝ ∞ theta ∧
      (∀ p, (∀ j, 0 ≤ p j ∧ p j ≤ 2*Real.pi) →
        phase (theta p)=sourceLiftPaths v hv q₀ h₀ p transportFinish*star q₀) ∧
      (∀ p, (∀ j, 0 ≤ p j ∧ p j ≤ 2*Real.pi) →
        (∃ j, p j ≤ eta ∨ 2*Real.pi-eta ≤ p j) → theta p=0) := by
  let s := spinOfVector sc
  have hsn : ‖s‖=1 := (spinOfVector_norm sc).trans hsc
  let q₀ := northSeed s
  have h₀ : ‖q₀‖=1 := northSeed_norm s rfl hsn hm
  have hi : hopf q₀=s := northSeed_hopf s rfl hsn hm
  refine ⟨q₀,h₀,terminalRealPhase v hv q₀ h₀,rfl,contDiff_terminalRealPhase v hv q₀ h₀,?_,?_⟩
  · intro p hsquare
    change phase (terminalRealPhase v hv q₀ h₀ p)=terminalRatio v hv q₀ h₀ p
    simpa only [transversePair_eta] using
      terminalRealPhase_reconstruct v hv hu q₀ h₀ hp eta he s hc hi (p 0) (p 1) (hsquare 1)
  · intro p hsquare hboundary
    exact terminalRealPhase_boundary_zero v hv hu q₀ h₀ hp eta he s hc hi p hsquare hboundary

-- Concrete cutoff, including the parameter formula of the effective backend.
example (eta : ℝ) (he : 0<eta) : 0<gluingWidth eta ∧ gluingWidth eta ≤ eta :=
  ⟨gluingWidth_pos he,gluingWidth_le_eta he⟩

example (eta x : ℝ) (he : eta ≤ (2*Real.pi)/2) :
    gluingCutoff eta x=Real.smoothTransition ((x-(2*Real.pi-eta/2))/(eta/4)) :=
  gluingCutoff_eq_backend he x

example (eta : ℝ) (he : 0<eta) :
    gluingCutoff eta (physicalPeriod-2*gluingWidth eta)=0 ∧
      gluingCutoff eta (physicalPeriod-gluingWidth eta)=1 :=
  ⟨gluingCutoff_zero he le_rfl,gluingCutoff_one he le_rfl⟩

-- Six whole collars with one constant value, rather than face/vertex matching only.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (q₀ : Quaternion ℝ) (h₀ : ‖q₀‖=1) (hp : IsPeriodicField (fun x => expectedSpinVector (v x)))
    (eta : ℝ) (he : 0<eta) (sc : Quaternion ℝ)
    (hc : HasConstantCollar (fun x => expectedSpinVector (v x)) eta sc)
    (hi : star q₀*expectedAxis*q₀=sc) : ∀ x,
      (∀ j, 0 ≤ x j ∧ x j ≤ 2*Real.pi) →
      (∃ j, x j ≤ gluingWidth eta ∨ 2*Real.pi-gluingWidth eta ≤ x j) →
      correctedReference v hv q₀ h₀ eta x=q₀ :=
  correctedReference_collar v hv hu q₀ h₀ hp eta he sc hc hi

-- Negative and positive lattice coordinates wrap to the same exact seam point.
example : wrapPoint (latticeShift ![-2,0,3])=0 := by
  simpa only [zero_add,wrapPoint_zero] using wrapPoint_periodic (0 : SpatialPoint) ![-2,0,3]

example (f : QuaternionField) (delta : ℝ) (hd : 0<delta) (hL : delta ≤ (2*Real.pi)/8)
    (qc : Quaternion ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasConstantCollar f delta qc) :
    ContDiff ℝ ∞ (periodicExtension f) ∧
      ∀ x (n : Fin 3 → ℤ), periodicExtension f (x+WithLp.toLp 2 (fun j => (2*Real.pi)*(n j : ℝ)))=
        periodicExtension f x := ⟨contDiff_periodicExtension f hf delta hd hL qc hc,periodicExtension_periodic f⟩

-- The upper face is identified with zero using the common collar value.
example (f : QuaternionField) (delta : ℝ) (hd : 0<delta) (qc : Quaternion ℝ)
    (hc : HasConstantCollar f delta qc) :
    periodicExtension f (WithLp.toLp 2 ![2*Real.pi,Real.pi,Real.pi])=f (WithLp.toLp 2 ![2*Real.pi,Real.pi,Real.pi]) := by
  apply periodicExtension_eq_on_cube f delta hd qc hc
  intro j
  fin_cases j
  · change 0 ≤ 2*Real.pi ∧ 2*Real.pi ≤ 2*Real.pi
    exact ⟨by positivity,le_rfl⟩
  · change 0 ≤ Real.pi ∧ Real.pi ≤ 2*Real.pi
    exact ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
  · change 0 ≤ Real.pi ∧ Real.pi ≤ 2*Real.pi
    exact ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩

-- Euclidean separation of a given closed ball from the cube boundary is enough.
-- No reference lift, background value, initial quaternion, or chart choice is input.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ x, ‖v x‖=1)
    (hp : ∀ x (n : Fin 3 → ℤ), v (x+WithLp.toLp 2 (fun j => (2*Real.pi)*(n j : ℝ)))=v x)
    (c : EuclideanSpace ℝ (Fin 3)) (r mu : ℝ) (hm : 0<mu)
    (hB : ∀ x ∈ Metric.closedBall c r, ∀ j, 0 ≤ x j ∧ x j ≤ 2*Real.pi)
    (hgap : ∀ x ∈ Metric.closedBall c r, ∀ z,
      ((∀ j, 0 ≤ z j ∧ z j ≤ 2*Real.pi) ∧ (∃ j, z j=0 ∨ z j=2*Real.pi)) → mu ≤ ‖x-z‖)
    (hoff : ∀ x y, (∀ j, 0 ≤ x j ∧ x j ≤ 2*Real.pi) →
      (∀ j, 0 ≤ y j ∧ y j ≤ 2*Real.pi) → x ∉ Metric.closedBall c r → y ∉ Metric.closedBall c r → v x=v y) :
    ∃ q : EuclideanSpace ℝ (Fin 3) → Quaternion ℝ, ContDiff ℝ ∞ q ∧
      (∀ x, ‖q x‖=1 ∧ star (q x)*expectedAxis*q x=expectedSpinVector (v x)) ∧
      (∀ x (n : Fin 3 → ℤ), q (x+WithLp.toLp 2 (fun j => (2*Real.pi)*(n j : ℝ)))=q x) ∧
      ((q 0=northSeed (expectedSpinVector (v 0)) ∧ (1/2 : ℝ)<(q 0).re) ∨
       (q 0=southSeed (expectedSpinVector (v 0)) ∧ (1/2 : ℝ)<(q 0).imJ)) := by
  obtain ⟨q,hper,hq,hchart⟩ := exists_periodicReference_from_support v hv hu hp (Metric.closedBall c r) hB mu hm hgap hoff
  exact ⟨q,hq.1,hq.2,hper,hchart⟩

-- Chronological, precision-labelled queries and a genuinely noncommuting word.
private def integerTraceOracle (label : ℚ × ℕ) : Fin 3 → ℤ :=
  if label.1=0 then ![1,0,0] else ![0,1,0]

example : cayleyQuerySchedule 2 7=[(0,7),(1/2,7)] := by decide +kernel

example : (cayleyOracleExecution 2 0 integerTraceOracle).numerator=
    (⟨225,120,120,64⟩ : Quaternion ℤ) := by
  apply Quaternion.ext <;> decide +kernel

example : (cayleyOracleExecution 2 0 integerTraceOracle).denominator=289 := by decide +kernel

-- Kernel reduction, including the exact square boundary and non-square branch.
example : cayleyCeilSqrt 4=2 ∧ cayleyCeilSqrt (17/4)=3 := by decide +kernel
example : cayleySteps 1 1 (1/64)=64 ∧ cayleyPrecision (1/64)=8 := by decide +kernel
example : cayleySteps 0 0 (1/16)=3 ∧ cayleyPrecision (1/16)=6 := by decide +kernel

-- Reported source charges and values use the same callback answers.
example : (cayleyChargedExecution 2 0 (fun label =>
    (integerTraceOracle label,if label.1=0 then 17 else 19))).state.numerator=
      (⟨225,120,120,64⟩ : Quaternion ℤ) ∧
    (cayleyChargedExecution 2 0 (fun label =>
      (integerTraceOracle label,if label.1=0 then 17 else 19))).sourceFee=36 := by
  constructor
  · apply Quaternion.ext <;> decide +kernel
  · decide +kernel

-- Only the word is unit. The approximate initial value need not be unit.
example : ‖((2 : Quaternion ℝ)*decodeCayleyState (cayleyOracleExecution 2 0 integerTraceOracle))‖=2 := by
  have hn : ‖decodeCayleyState (cayleyOracleExecution 2 0 integerTraceOracle)‖=1 := by
    rw [cayleyOracleExecution_eq]
    exact cayleyIntegerRun_unit 2 0 (by decide) _ 2
  rw [norm_mul,hn,mul_one]
  change ‖((2 : ℝ) : Quaternion ℝ)‖=2
  rw [Quaternion.norm_coe]
  norm_num

-- Literal independent global contract: every positive step count and every
-- precision approximate the same ODE solution, with initial error added.
example (q k : ℝ → Quaternion ℝ) (D b : ℕ) (hD : 0<D)
    (oracle : ℚ × ℕ → Fin 3 → ℤ) (hk : ContinuousOn k (Set.Icc 0 1))
    (hp : ∀ t ∈ Set.Icc 0 1, (k t).re=0)
    (hq : ∀ t ∈ Set.Icc 0 1, HasDerivWithinAt q (q t*k t) (Set.Icc 0 1) t)
    (hu : ∀ t ∈ Set.Icc 0 1, ‖q t‖=1) (K M : ℝ)
    (hK : ∀ t ∈ Set.Icc 0 1, ‖k t‖ ≤ K)
    (hM : ∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 1, ‖k t-k s‖ ≤ M*|t-s|)
    (ha : ∀ j < D, ‖dyadicCoefficient b (oracle ((j : ℚ)/(D : ℚ),b))-k ((j : ℝ)/D)‖ ≤ (2^b : ℝ)⁻¹)
    (initial : Quaternion ℝ) (d : ℝ) (hi : ‖initial-q 0‖ ≤ d) :
    ‖initial*decodeCayleyState (cayleyOracleExecution D b oracle)-q 1‖ ≤
      d+M/(2*(D : ℝ))+(2^b : ℝ)⁻¹+(K+(2^b : ℝ)⁻¹)^3/(12*(D : ℝ)^2) :=
  cayleyOracleExecution_error D b hD oracle hk hp hq hu K M hK hM ha initial d hi

-- The producer is derived from the original three-vector source. No unknown
-- q-curve is an input; physical time and its coefficient scaling are explicit.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ y, ‖v y‖=1) (q₀ : Quaternion ℝ) (h₀ : ‖q₀‖=1)
    (z : EuclideanSpace ℝ (Fin 2)) (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 2*Real.pi)
    (K M tol : ℚ) (hK : 0 ≤ K) (ht : 0<tol) (ht1 : tol ≤ 1)
    (oracle : ℚ × ℕ → Fin 3 → ℤ)
    (hb : ∀ t ∈ Set.Icc 0 1, ‖x • sourceHorizontalQuaternion v (sourcePosition (z,x*t))‖ ≤ (K : ℝ))
    (hlip : ∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 1,
      ‖x • sourceHorizontalQuaternion v (sourcePosition (z,x*t))-
        x • sourceHorizontalQuaternion v (sourcePosition (z,x*s))‖ ≤ (M : ℝ)*|t-s|)
    (ha : ∀ j < cayleySteps K M tol,
      ‖dyadicCoefficient (cayleyPrecision tol)
        (oracle ((j : ℚ)/(cayleySteps K M tol : ℚ),cayleyPrecision tol))-
        x • sourceHorizontalQuaternion v (sourcePosition (z,x*((j : ℝ)/(cayleySteps K M tol : ℝ))))‖ ≤
          (2^cayleyPrecision tol : ℝ)⁻¹)
    (initial : Quaternion ℝ) (d : ℝ) (hi : ‖initial-q₀‖ ≤ d) :
    ‖initial*decodeCayleyState (cayleyPlannedExecution K M tol oracle)-sourceLiftExtension v hv q₀ h₀ (z,x)‖ ≤
      d+(tol : ℝ) :=
  cayleyPlannedSource_error v hv hu q₀ h₀ z x hx K M tol hK ht ht1 oracle hb hlip ha initial d hi

-- Nearest dyadics use the executable floor and round ties upwards, including
-- negative ties. No exact real equality is used by the finite adapter.
example : nearestDyadicNumerator (-1/2) 0=0 ∧ nearestDyadicNumerator (-3/2) 0= -1 := by decide +kernel
example : physicalLineOverhead (1/2)=0 ∧ physicalLineOverhead 2=1 := by decide +kernel
example : spinCoefficientOverhead 4=7 := by decide +kernel

-- Same rational analytic source as the physical Python regression. Quantizing
-- both spin and derivative implements coordinate-error source access.
private def analyticLineSource (label : (Fin 3 → ℚ) × ℕ) : RationalSpinSample :=
  let u := label.1 0
  let den := 1+u*u
  let s : Fin 3 → ℚ := ![(1-u*u)/den,2*u/den,0]
  let d : Fin 3 → ℚ := ![-4*u/den^2,2*(1-u*u)/den^2,0]
  ((fun j => (nearestDyadicNumerator (s j) label.2 : ℚ)/(2^label.2 : ℚ)),
   (fun j => (nearestDyadicNumerator (d j) label.2 : ℚ)/(2^label.2 : ℚ)))

-- Physical length two: coefficient query (1/2,0) must query the original
-- source at (1,1/3,2/7), b=8, rather than at normalized time or precision zero.
example : let a := physicalCoefficientSourceQuery (1/3) (2/7) 2 2 (1/2,0)
    (a.1 0,a.1 1,a.1 2,a.2)=(1,1/3,2/7,8) := by decide +kernel
example : let a := physicalCoefficientOracle analyticLineSource (1/3) (2/7) 2 2 (1/2,0)
    (a 0,a 1,a 2)=(0,0,-1) := by decide +kernel
example : let s := cayleyOracleExecution 2 0 (physicalCoefficientOracle analyticLineSource (1/3) (2/7) 2 2)
    (s.numerator.re,s.numerator.imI,s.numerator.imJ,s.numerator.imK,s.denominator)=(52,0,0,-336,340) := by decide +kernel

-- Also compile and execute the finite adapter; the kernel proof above remains
-- the mathematical certificate, independently of this evaluation result.
/-- info: true -/
#guard_msgs in
#eval let s := cayleyOracleExecution 2 0 (physicalCoefficientOracle analyticLineSource (1/3) (2/7) 2 2)
  decide ((s.numerator.re,s.numerator.imI,s.numerator.imJ,s.numerator.imK,s.denominator)=(52,0,0,-336,340))

-- Charge is projected from the same original answer, after both precision
-- increments. A zero-length line still has a finite, explicitly charged run.
example : let out := physicalCayleyChargedExecution (fun label =>
    (analyticLineSource label,label.2+1)) (1/3) (2/7) 0 0 0 1
    (out.state.numerator.re,out.state.denominator,out.sourceFee)=(64,64,8) := by decide +kernel

example (x y z m1 m2 tol : ℚ) (hx : 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2*Real.pi)
    (hy : 0 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2*Real.pi) (hz : 0 ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2*Real.pi) :
    ∀ query ∈ physicalCayleySourceSchedule y z x m1 m2 tol,
      ∀ i, 0 ≤ (query.1 i : ℝ) ∧ (query.1 i : ℝ) ≤ 2*Real.pi :=
  physicalCayleySourceSchedule_legal y z x m1 m2 tol hx hy hz

-- All first/second source derivatives are actual derivatives of the original
-- three-vector field. These are not coefficient or unknown lift hypotheses.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (a : EuclideanSpace ℝ (Fin 3)) :
    sourceXXDerivative v a=expectedSpinVector
      (fderiv ℝ (fun w => fderiv ℝ v w (EuclideanSpace.single 0 1)) a (EuclideanSpace.single 0 1)) :=
  sourceXXDerivative_eq_spin v hv a

-- The complete literal source-to-word endpoint contract. Only original source
-- accuracy is assumed; there is no coefficient oracle accuracy premise.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ a, ‖v a‖=1) (source : (Fin 3 → ℚ) × ℕ → RationalSpinSample)
    (ha : ∀ (a : Fin 3 → ℚ) (b : ℕ), (∀ j, 0 ≤ (a j : ℝ) ∧ (a j : ℝ) ≤ 2*Real.pi) →
      (∀ j, |((source (a,b)).1 j : ℝ)-v (WithLp.toLp 2 (fun i => (a i : ℝ))) j| ≤ (2^b : ℝ)⁻¹) ∧
      (∀ j, |((source (a,b)).2 j : ℝ)-fderiv ℝ v (WithLp.toLp 2 (fun i => (a i : ℝ)))
        (EuclideanSpace.single 0 1) j| ≤ (2^b : ℝ)⁻¹))
    (x y z m1 m2 tol : ℚ) (hx : 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2*Real.pi)
    (hy : 0 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2*Real.pi) (hz : 0 ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2*Real.pi)
    (hm1 : 0 ≤ m1) (ht : 0<tol) (ht1 : tol ≤ 1)
    (h1 : ∀ u ∈ Set.Icc 0 (x : ℝ),
      ‖fderiv ℝ v (sourcePosition (rationalTransversePoint y z,u)) (EuclideanSpace.single 0 1)‖ ≤ (m1 : ℝ))
    (h2 : ∀ u ∈ Set.Icc 0 (x : ℝ),
      ‖fderiv ℝ (fun w => fderiv ℝ v w (EuclideanSpace.single 0 1))
        (sourcePosition (rationalTransversePoint y z,u)) (EuclideanSpace.single 0 1)‖ ≤ (m2 : ℝ))
    (q₀ initial : Quaternion ℝ) (h₀ : ‖q₀‖=1) (d : ℝ) (hi : ‖initial-q₀‖ ≤ d) :
    ‖initial*decodeCayleyState (physicalCayleyExecution source y z x m1 m2 tol)-
      sourceLiftExtension v hv q₀ h₀ (WithLp.toLp 2 ![(y : ℝ),(z : ℝ)],(x : ℝ))‖ ≤ d+(tol : ℝ) := by
  apply physicalCayleyExecution_error v hv hu source ha y z x m1 m2 tol hx hy hz hm1 ht ht1
  · intro u hu
    simpa only [sourceXDerivative_eq_spin v hv,spinOfVector_norm] using h1 u hu
  · intro u hu
    simpa only [sourceXXDerivative_eq_spin v hv,spinOfVector_norm] using h2 u hu
  · exact hi

-- Strict coarse comparisons and exact dyadic root boundaries.
example : chooseSeedChart ![-7/16,1,0]=SeedChart.south ∧
    chooseSeedChart ![-7/16+1/1024,1,0]=SeedChart.north := by decide +kernel
example : seedSqrtFloor 2 4=11/8 ∧ seedSqrtFloor (1/4) 8=1/2 := by decide +kernel
example : seedValuePrecision (1/64)=11 ∧ seedValuePrecision (1/65536)=21 := by decide +kernel

private def northPoleSource (_label : (Fin 3 → ℚ) × ℕ) : RationalSpinSample := (![1,0,0],0)

example : (seededPhysicalSourceSchedule (1/3) (2/7) 0 0 0 1).map
    (fun q => (q.1 0,q.1 1,q.1 2,q.2))=
      [(0,0,0,4),(0,0,0,8),(0,1/3,2/7,9),(0,1/3,2/7,9)] := by decide +kernel

-- Fully executable seeded values, including both prefix source charges.
example : let r := seededPhysicalChargedValue (fun q => (northPoleSource q,q.2+1)) (1/3) (2/7) 0 0 0 1
    (r.value.re,r.value.imI,r.value.imJ,r.value.imK,r.sourceFee,r.chart)=(1,0,0,0,34,SeedChart.north) := by decide +kernel

/-- info: true -/
#guard_msgs in
#eval let r := seededPhysicalChargedValue (fun q => (northPoleSource q,q.2+1)) (1/3) (2/7) 0 0 0 1
  decide ((r.value.re,r.value.imI,r.value.imJ,r.value.imK,r.sourceFee,r.chart)=(1,0,0,0,34,SeedChart.north))

-- An honest coarse query can select north while the finer approximate value
-- would select south if incorrectly reused for chart selection.
private def biasedSeedSource (q : (Fin 3 → ℚ) × ℕ) : RationalSpinSample :=
  let t : ℚ := 34641/20000
  let s : Fin 3 → ℚ := ![(1-t*t)/(1+t*t),2*t/(1+t*t),0]
  let e : ℚ := (2^q.2 : ℚ)⁻¹
  (![s 0+(if q.2=4 then e else -e),s 1+e,s 2-e],0)

example : chosenOriginChart biasedSeedSource=SeedChart.north ∧
    chooseSeedChart (originSpinSamples biasedSeedSource 11)=SeedChart.south := by decide +kernel
example : Quaternion.normSq (originSeedApproximation biasedSeedSource (1/64))≠1 := by decide +kernel

-- Source-derived seeds satisfy the literal native unit/Hopf convention.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hu : ∀ a, ‖v a‖=1)
    (source : (Fin 3 → ℚ) × ℕ → RationalSpinSample) (hs : OriginalSpinSourceAccurate v source) :
    ‖chosenOriginSeed v source‖=1 ∧
      star (chosenOriginSeed v source)*expectedAxis*chosenOriginSeed v source=expectedSpinVector (v 0) :=
  ⟨(chosenOriginSeed_spec v hu source hs).1,(chosenOriginSeed_spec v hu source hs).2.1⟩

-- Complete source-to-seeded-value contract: no initial quaternion, initial
-- error, known lift, or coefficient oracle accuracy is an input anymore.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ a, ‖v a‖=1) (source : (Fin 3 → ℚ) × ℕ → RationalSpinSample)
    (hs : ∀ (a : Fin 3 → ℚ) (b : ℕ), (∀ j, 0 ≤ (a j : ℝ) ∧ (a j : ℝ) ≤ 2*Real.pi) →
      (∀ j, |((source (a,b)).1 j : ℝ)-v (WithLp.toLp 2 (fun i => (a i : ℝ))) j| ≤ (2^b : ℝ)⁻¹) ∧
      (∀ j, |((source (a,b)).2 j : ℝ)-fderiv ℝ v (WithLp.toLp 2 (fun i => (a i : ℝ)))
        (EuclideanSpace.single 0 1) j| ≤ (2^b : ℝ)⁻¹))
    (x y z m1 m2 tol : ℚ) (hx : 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2*Real.pi)
    (hy : 0 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2*Real.pi) (hz : 0 ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2*Real.pi)
    (hm1 : 0 ≤ m1) (ht : 0<tol) (ht1 : tol ≤ 1)
    (h1 : ∀ u ∈ Set.Icc 0 (x : ℝ),
      ‖fderiv ℝ v (sourcePosition (rationalTransversePoint y z,u)) (EuclideanSpace.single 0 1)‖ ≤ (m1 : ℝ))
    (h2 : ∀ u ∈ Set.Icc 0 (x : ℝ),
      ‖fderiv ℝ (fun w => fderiv ℝ v w (EuclideanSpace.single 0 1))
        (sourcePosition (rationalTransversePoint y z,u)) (EuclideanSpace.single 0 1)‖ ≤ (m2 : ℝ)) :
    ‖rationalQuaternionCast (seededPhysicalValue source y z x m1 m2 tol)-
      sourceLiftSpatialExtension v hv (chosenOriginSeed v source) (chosenOriginSeed_spec v hu source hs).1
        (WithLp.toLp 2 ![(x : ℝ),(y : ℝ),(z : ℝ)])‖ ≤ (tol : ℝ) := by
  apply seededPhysicalValue_error v hv hu source hs y z x m1 m2 tol hx hy hz hm1 ht ht1
  · intro u hu
    simpa only [sourceXDerivative_eq_spin v hv,spinOfVector_norm] using h1 u hu
  · intro u hu
    simpa only [sourceXXDerivative_eq_spin v hv,spinOfVector_norm] using h2 u hu

-- Original ball geometry also connects this source-selected seed to the
-- exact raw global smooth unit Hopf field. No initial point or background
-- value is supplied by this consumer; periodic correction remains separate.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ a, ‖v a‖=1) (hp : IsPeriodicField v)
    (source : (Fin 3 → ℚ) × ℕ → RationalSpinSample) (hs : OriginalSpinSourceAccurate v source)
    (c : EuclideanSpace ℝ (Fin 3)) (r mu : ℝ) (hm : 0<mu)
    (hB : ∀ a ∈ Metric.closedBall c r, ∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi)
    (hg : ∀ a ∈ Metric.closedBall c r, ∀ b,
      ((∀ i, 0 ≤ b i ∧ b i ≤ 2*Real.pi) ∧ (∃ i, b i=0 ∨ b i=2*Real.pi)) → mu ≤ ‖a-b‖)
    (hoff : ∀ a b, (∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi) → (∀ i, 0 ≤ b i ∧ b i ≤ 2*Real.pi) →
      a ∉ Metric.closedBall c r → b ∉ Metric.closedBall c r → v a=v b) :
    let q := sourceLiftSpatialExtension v hv (chosenOriginSeed v source) (chosenOriginSeed_spec v hu source hs).1
    ContDiff ℝ ∞ q ∧ ∀ a, ‖q a‖=1 ∧ star (q a)*expectedAxis*q a=expectedSpinVector (v a) :=
  chosenOriginRaw_from_support v hv hu hp source hs (Metric.closedBall c r) hB mu hm hg hoff

example (x y z m1 m2 tol : ℚ) (hx : 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2*Real.pi)
    (hy : 0 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2*Real.pi) (hz : 0 ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2*Real.pi) :
    ∀ query ∈ seededPhysicalSourceSchedule y z x m1 m2 tol,
      ∀ i, 0 ≤ (query.1 i : ℝ) ∧ (query.1 i : ℝ) ≤ 2*Real.pi :=
  seededPhysicalSourceSchedule_legal y z x m1 m2 tol hx hy hz

-- Exact first-successful-term behavior, including a threshold equality and
-- negative arguments. These agree with the existing Python loop.
example : rationalArctan (1/2) (1/100)=⟨11/24,1/160,2⟩ ∧
    rationalArctan (-1/2) (1/100)=⟨-11/24,1/160,2⟩ := by decide +kernel
example : rationalArctan (1/2) (1/24)=⟨1/2,1/24,1⟩ ∧
    rationalArctan 0 (1/100)=⟨0,0,0⟩ := by decide +kernel
example : rationalPi (1/8)=⟨3804/1195,218431204/5119469625,2⟩ := by decide +kernel
example : periodLower 8=6433/1024 ∧ periodLower 12=102943/16384 := by decide +kernel

example (x tau : ℚ) (hx : |x| ≤ (1/2 : ℚ)) (ht : 0<tau) :
    |((rationalArctan x tau).value : ℝ)-Real.arctan (x : ℝ)| ≤ ((rationalArctan x tau).error : ℝ) :=
  rationalArctan_error x tau hx ht

example (b : ℕ) : 6<(periodLower b : ℝ) ∧ (periodLower b : ℝ) ≤ 2*Real.pi ∧
    2*Real.pi-(periodLower b : ℝ) ≤ (2^b : ℝ)⁻¹ ∧ (periodLower b : ℝ)<7 := periodLower_spec b
example (b : ℕ) : ∃ n : ℤ, periodLower b=(n : ℚ)/(2^(b+2) : ℚ) := periodLower_encoding b
example (b : ℕ) : (rationalPi ((2^(b+3) : ℚ)⁻¹)).terms ≤ 2*(b+8) := periodMachin_terms b

private def affineRescaleSource (q : (Fin 3 → ℚ) × ℕ) : RationalSpinSample := (q.1,![1,0,0])

example : let q := rescaleSourceQuery 2 4 (![1,1/3,2/7],2)
    (q.1 0,q.1 1,q.1 2,q.2)=(102943/16384,102943/49152,102943/57344,12) := by decide +kernel
example : let s := rescaledSpinSamples affineRescaleSource 2 4 (![1,1/3,2/7],2)
    (s.1 0,s.1 1,s.1 2,s.2 0,s.2 1,s.2 2)=
      (102943/16384,102943/49152,102943/57344,102943/16384,0,0) := by decide +kernel

-- Zero-derivative inputs retain the shortcut. Raw source requests occur at
-- precision 4+7 and 8+7, so reported fees b+1 sum to 28, with one fixed chart.
example : let r := rescaledLineChargedValue (fun q => (northPoleSource q,q.2+1)) 0 0 ![1,1/3,2/7] 1
    (r.value.re,r.value.imI,r.value.imJ,r.value.imK,r.sourceFee,r.chart)=(1,0,0,0,28,SeedChart.north) := by decide +kernel

/-- info: true -/
#guard_msgs in
#eval let r := rescaledLineChargedValue (fun q => (northPoleSource q,q.2+1)) 0 0 ![1,1/3,2/7] 1
  decide ((r.value.re,r.value.imI,r.value.imJ,r.value.imK,r.sourceFee,r.chart)=(1,0,0,0,28,SeedChart.north))

-- A positive derivative bound exercises the full normalized period/seed/word
-- composition. This exact rational tuple is independently reproduced by the
-- Python Reference.line at (1/8,1/3,2/7), physical bounds (2,4), tolerance 1.
/-- info: true -/
#guard_msgs in
#eval let q := rescaledLineValue analyticLineSource 2 4 ![1/8,1/3,2/7] 1
  decide ((q.re,q.imI,q.imJ,q.imK)=
    (5223882308979971342911752911878634552512426421223/6731965536889310851813875999886971702732090157625,
      0,0,-4246223452880391046397958111510692620010906071336/6731965536889310851813875999886971702732090157625))

/-- info: true -/
#guard_msgs in
#eval let r := rescaledLineChargedValue (fun q => (analyticLineSource q,q.2+1)) 2 4 ![1/8,1/3,2/7] 1
  decide (r.sourceFee=307 ∧ r.value.re=
    5223882308979971342911752911878634552512426421223/6731965536889310851813875999886971702732090157625)

-- Literal complete contract: source accuracy, actual first/mixed second
-- derivatives, and unit rational coordinates suffice. There is no pi oracle,
-- moving-period target, initial quaternion or coefficient-accuracy premise.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ a, ‖v a‖=1) (source : (Fin 3 → ℚ) × ℕ → RationalSpinSample)
    (hs : ∀ (a : Fin 3 → ℚ) (b : ℕ), (∀ j, 0 ≤ (a j : ℝ) ∧ (a j : ℝ) ≤ 2*Real.pi) →
      (∀ j, |((source (a,b)).1 j : ℝ)-v (WithLp.toLp 2 (fun i => (a i : ℝ))) j| ≤ (2^b : ℝ)⁻¹) ∧
      (∀ j, |((source (a,b)).2 j : ℝ)-fderiv ℝ v (WithLp.toLp 2 (fun i => (a i : ℝ)))
        (EuclideanSpace.single 0 1) j| ≤ (2^b : ℝ)⁻¹))
    (m1 m2 : ℚ) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2)
    (h1 : ∀ a, (∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi) → ∀ j,
      ‖fderiv ℝ v a (EuclideanSpace.single j 1)‖ ≤ (m1 : ℝ))
    (h2 : ∀ a, (∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi) → ∀ j,
      ‖fderiv ℝ (fun w => fderiv ℝ v w (EuclideanSpace.single 0 1)) a (EuclideanSpace.single j 1)‖ ≤ (m2 : ℝ))
    (a : Fin 3 → ℚ) (ha : ∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ 1)
    (tau : ℚ) (ht : 0<tau) (ht1 : tau ≤ 1) :
    ‖rationalQuaternionCast (rescaledLineValue source m1 m2 a tau)-
      sourceLiftSpatialExtension v hv (rescaledOriginSeed v source m1 m2)
        (rescaledOriginSeed_spec v hu source hs m1 m2).1 ((2*Real.pi) • WithLp.toLp 2 (fun i => (a i : ℝ)))‖ ≤ (tau : ℝ) :=
  rescaledLineValue_error v hv hu source hs m1 m2 hm1 hm2 ⟨h1,h2⟩ a ha tau ht ht1

-- The original support geometry connects this actual normalized callback's
-- chosen seed to the same global raw unit Hopf field. Periodicity is separate.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ a, ‖v a‖=1) (hp : IsPeriodicField v)
    (source : (Fin 3 → ℚ) × ℕ → RationalSpinSample) (hs : OriginalSpinSourceAccurate v source)
    (m1 m2 : ℚ) (B : Set (EuclideanSpace ℝ (Fin 3)))
    (hB : ∀ a ∈ B, ∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi) (mu : ℝ) (hm : 0<mu)
    (hg : ∀ a ∈ B, ∀ b, ((∀ i, 0 ≤ b i ∧ b i ≤ 2*Real.pi) ∧
      (∃ i, b i=0 ∨ b i=2*Real.pi)) → mu ≤ ‖a-b‖)
    (hoff : ∀ a b, (∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi) → (∀ i, 0 ≤ b i ∧ b i ≤ 2*Real.pi) →
      a ∉ B → b ∉ B → v a=v b) :
    let q := sourceLiftSpatialExtension v hv (rescaledOriginSeed v source m1 m2) (rescaledOriginSeed_spec v hu source hs m1 m2).1
    ContDiff ℝ ∞ q ∧ ∀ a, ‖q a‖=1 ∧ star (q a)*expectedAxis*q a=expectedSpinVector (v a) :=
  rescaledOriginRaw_from_support v hv hu hp source hs m1 m2 B hB mu hm hg hoff

-- Branch guards apply to the actual noisy relative sample, including re=0.
example : rationalPhaseStep (1,0) (-1,0) (1/100)=none ∧
    rationalPhaseStep (1,0) (0,1) (1/100)=none ∧
    rationalPhaseStep (1,0) (1,1/2) (1/24)=some ⟨1/2,1/24,1⟩ := by decide +kernel

private def fullTurn (t : ℚ) : RationalCircleSample :=
  let a := 1-2*t
  let b := t*(1-t)
  ((a*a-b*b)/(a*a+b*b),2*a*b/(a*a+b*b))

private def turnSample (label : ℚ × ℕ) : RationalCircleSample :=
  let p : ℚ := 2^label.2
  let q := fullTurn label.1
  ((⌊q.1*p+1/2⌋ : ℚ)/p,(⌊q.2*p+1/2⌋ : ℚ)/p)

private def noisyTurnSample (label : ℚ × ℕ) : RationalCircleSample :=
  let q := fullTurn label.1
  let e := (2^label.2 : ℚ)⁻¹
  let sign : ℚ := if label.1.num%2=0 then -1 else 1
  (q.1*(1-e/4)-q.2*sign*e/4,q.2*(1-e/4)+q.1*sign*e/4)

example : fullTurn 1=(1,0) ∧
    (noisyTurnSample (1,11)).1^2+(noisyTurnSample (1,11)).2^2≠1 := by decide +kernel

-- These executable values independently match Python's rational loop to
-- twelve decimal places. Both preserve a full turn although k(1)=k(0)=1.
-- The second callback is deliberately nonunit. Neither is a full spin input.
/-- info: true -/
#guard_msgs in
#eval match rationalPhaseLog turnSample 1 24 (1/256) with
  | none => false
  | some r => decide (6<r.value ∧ r.value<7 ∧ r.errorBound ≤ 1/256 ∧
      (⌊r.value*10^12⌋,⌊r.errorBound*10^12⌋,r.steps,r.precision)=(6283430882550,1259677977,192,11))

/-- info: true -/
#guard_msgs in
#eval match rationalPhaseLog noisyTurnSample 1 24 (1/256) with
  | none => false
  | some r => decide (6<r.value ∧ r.value<7 ∧ r.errorBound ≤ 1/256 ∧
      (⌊r.value*10^12⌋,⌊r.errorBound*10^12⌋,r.steps,r.precision)=(6283553371941,1260077033,192,11))

-- The source-only program prepares its own chart, then uses the cached chart
-- in every terminal sample. The zero-derivative shortcut remains executable.
example : sourcePhaseLog northPoleSource 0 0 (1/3) (2/7) (1/128)=
    some ⟨0,0,1/512,1,10,0⟩ := by decide +kernel

-- Complete literal original-source consumer: only original value/derivative
-- accuracy and original first/mixed second bounds occur. The real endpoint
-- phase, initial seed, circle callback and its modulus are all constructed.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ a, ‖v a‖=1) (hp : IsPeriodicField v)
    (source : (Fin 3 → ℚ) × ℕ → RationalSpinSample)
    (hs : ∀ (a : Fin 3 → ℚ) (b : ℕ), (∀ j, 0 ≤ (a j : ℝ) ∧ (a j : ℝ) ≤ 2*Real.pi) →
      (∀ j, |((source (a,b)).1 j : ℝ)-v (WithLp.toLp 2 (fun i => (a i : ℝ))) j| ≤ (2^b : ℝ)⁻¹) ∧
      (∀ j, |((source (a,b)).2 j : ℝ)-fderiv ℝ v (WithLp.toLp 2 (fun i => (a i : ℝ)))
        (EuclideanSpace.single 0 1) j| ≤ (2^b : ℝ)⁻¹))
    (m1 m2 : ℚ) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2)
    (h1 : ∀ a, (∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi) → ∀ j,
      ‖fderiv ℝ v a (EuclideanSpace.single j 1)‖ ≤ (m1 : ℝ))
    (h2 : ∀ a, (∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi) → ∀ j,
      ‖fderiv ℝ (fun w => fderiv ℝ v w (EuclideanSpace.single 0 1)) a (EuclideanSpace.single j 1)‖ ≤ (m2 : ℝ))
    (c : EuclideanSpace ℝ (Fin 3)) (r mu : ℝ) (hm : 0<mu)
    (hB : ∀ a ∈ Metric.closedBall c r, ∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi)
    (hg : ∀ a ∈ Metric.closedBall c r, ∀ b,
      ((∀ i, 0 ≤ b i ∧ b i ≤ 2*Real.pi) ∧ (∃ i, b i=0 ∨ b i=2*Real.pi)) → mu ≤ ‖a-b‖)
    (hoff : ∀ a b, (∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi) → (∀ i, 0 ≤ b i ∧ b i ≤ 2*Real.pi) →
      a ∉ Metric.closedBall c r → b ∉ Metric.closedBall c r → v a=v b)
    (y z tau : ℚ) (hy : 0 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 1) (hz : 0 ≤ (z : ℝ) ∧ (z : ℝ) ≤ 1) (ht : 0<tau) :
    ∃ result, sourcePhaseLog source m1 m2 y z tau=some result ∧
      |(result.value : ℝ)-terminalRealPhase v hv (rescaledOriginSeed v source m1 m2)
        (rescaledOriginSeed_spec v hu source hs m1 m2).1
        ((2*Real.pi) • WithLp.toLp 2 ![(y : ℝ),(z : ℝ)])| ≤ (result.errorBound : ℝ) ∧
      result.errorBound ≤ tau ∧ result.steps=phaseLogSteps y (((7*m1)^2+49*m2)/2) ∧
      result.precision=phaseLogPrecision tau ∧
      result.terms ≤ result.steps*arctanFuel (tau/(2*(result.steps : ℚ))) :=
  sourcePhaseLog_error v hv hu hp source hs m1 m2 hm1 hm2 ⟨h1,h2⟩
    (Metric.closedBall c r) hB mu hm hg hoff y z tau hy hz ht

-- Actual unit-collar selection includes the clipping boundary. The target
-- width is L*eta; no equality with a mu/2 reference is asserted.
example : referenceUnitCollar (7/2)=1/8 ∧ referenceUnitCollar (7/4)=1/8 ∧
    referenceUnitCollar (7/8)=1/16 := by decide +kernel

example (eta x : ℝ) (he : 0<eta) (he1 : eta ≤ 1/2) :
    gluingCutoff ((2*Real.pi)*eta) ((2*Real.pi)*x)=
      Real.smoothTransition ((x-(1-eta/2))/(eta/4)) := gluingCutoff_scaled eta x he he1

-- Cutoff equality and next-term equality both use <=, exactly as Python.
-- At tolerance 1 the actual early cutoff returns 0 even at x=0.
example : rationalNegativeExp 0 1=⟨0,1,0⟩ ∧ rationalNegativeExp 0 (1/256)=⟨1,0,1⟩ ∧
    rationalNegativeExp 8 (1/256)=⟨0,1/256,0⟩ := by decide +kernel
example : rationalNegativeExp (1/2) (1/8)=⟨1/2,1/8,2⟩ ∧
    rationalNegativeExp (1/2) (1/48)=⟨5/8,1/48,3⟩ := by decide +kernel
example : rationalNegativeExp 2 (1/128)=⟨2947295521/21743271936,1/960,5⟩ ∧
    rationalNegativeExp (1/3) (1/1024)=⟨58/81,1/1944,4⟩ := by decide +kernel

example (x tau : ℚ) (hx : 0 ≤ x) (ht : 0<tau) :
    let r := rationalNegativeExp x tau
    |(r.value : ℝ)-Real.exp (-(x : ℝ))| ≤ (r.error : ℝ) ∧
      0 ≤ r.value ∧ r.value ≤ 1 ∧ 0 ≤ r.error ∧ r.error ≤ tau ∧
      r.terms ≤ 1+arctanFuel (tau/(2^negativeExpHalvings x : ℚ)) := rationalNegativeExp_spec x tau hx ht

example : rationalSmoothStep 0 (1/256)=⟨0,0,0⟩ ∧ rationalSmoothStep 1 (1/256)=⟨1,0,0⟩ := by decide +kernel

-- A nonconstant cutoff value in the real transition interior, reproduced
-- exactly by the unchanged Python smooth_step implementation.
/-- info: true -/
#guard_msgs in
#eval let r := rationalSmoothStep (1/3) (1/4096)
  decide (r.value=424453381090159153598056779397346161/2326721563057645899219047026964706161 ∧
    r.error=2187/73400320 ∧ r.terms=16)

example (x tau : ℚ) (ht : 0<tau) :
    let r := rationalSmoothStep x tau
    |(r.value : ℝ)-Real.smoothTransition (x : ℝ)| ≤ (r.error : ℝ) ∧
      0 ≤ r.value ∧ r.value ≤ 1 ∧ 0 ≤ r.error ∧ r.error ≤ tau := rationalSmoothStep_spec x tau ht

-- This source-only angle call actually evaluates the cutoff at 1/3.
-- Its constant spin makes lambda=0, so it is not a nonzero-phase witness.
/-- info: true -/
#guard_msgs in
#eval match sourceReferenceAngle northPoleSource 0 0 (1/8) (91/96) (1/2) (1/2) (1/64) with
  | none => false
  | some r => decide (r.value=0 ∧ r.error=1/8192 ∧ r.phaseResult.precision=14 ∧
      r.cutoffResult.value=424453381090159153598056779397346161/2326721563057645899219047026964706161)

-- Complete literal source-to-periodic-target consumer. Geometry fixes the
-- actual width (2*pi)*eta, and the exact decoder uses the source-selected
-- seed. No terminal phase, reference field, or lift modulus is an input.
-- This proves the transition angle's effect; finite rational cis remains.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ a, ‖v a‖=1) (hp : IsPeriodicField v)
    (source : (Fin 3 → ℚ) × ℕ → RationalSpinSample)
    (hs : ∀ (a : Fin 3 → ℚ) (b : ℕ), (∀ j, 0 ≤ (a j : ℝ) ∧ (a j : ℝ) ≤ 2*Real.pi) →
      (∀ j, |((source (a,b)).1 j : ℝ)-v (WithLp.toLp 2 (fun i => (a i : ℝ))) j| ≤ (2^b : ℝ)⁻¹) ∧
      (∀ j, |((source (a,b)).2 j : ℝ)-fderiv ℝ v (WithLp.toLp 2 (fun i => (a i : ℝ)))
        (EuclideanSpace.single 0 1) j| ≤ (2^b : ℝ)⁻¹))
    (m1 m2 : ℚ) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2)
    (h1 : ∀ a, (∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi) → ∀ j,
      ‖fderiv ℝ v a (EuclideanSpace.single j 1)‖ ≤ (m1 : ℝ))
    (h2 : ∀ a, (∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi) → ∀ j,
      ‖fderiv ℝ (fun w => fderiv ℝ v w (EuclideanSpace.single 0 1)) a (EuclideanSpace.single j 1)‖ ≤ (m2 : ℝ))
    (c : EuclideanSpace ℝ (Fin 3)) (radius mu : ℝ) (hm : 0<mu)
    (hB : ∀ a ∈ Metric.closedBall c radius, ∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi)
    (hg : ∀ a ∈ Metric.closedBall c radius, ∀ b,
      ((∀ i, 0 ≤ b i ∧ b i ≤ 2*Real.pi) ∧ (∃ i, b i=0 ∨ b i=2*Real.pi)) → mu ≤ ‖a-b‖)
    (hoff : ∀ a b, (∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi) → (∀ i, 0 ≤ b i ∧ b i ≤ 2*Real.pi) →
      a ∉ Metric.closedBall c radius → b ∉ Metric.closedBall c radius → v a=v b)
    (eta x y z tau : ℚ) (he : 0<eta) (he1 : eta ≤ 1/2) (hmargin : 7*(eta : ℝ) ≤ mu/2)
    (hx : 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1) (hy : 0 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 1)
    (hz : 0 ≤ (z : ℝ) ∧ (z : ℝ) ≤ 1) (htransition : 1-eta/2 ≤ x) (ht : 0<tau) :
    ∃ result, sourceReferenceAngle source m1 m2 eta x y z tau=some result ∧
      ‖phase (result.value : ℝ)*rescaledOriginSeed v source m1 m2-
        periodicReference v hv (rescaledOriginSeed v source m1 m2) (rescaledOriginSeed_spec v hu source hs m1 m2).1
          ((2*Real.pi)*(eta : ℝ)) ((2*Real.pi) • WithLp.toLp 2 ![(x : ℝ),(y : ℝ),(z : ℝ)])‖ ≤ (result.error : ℝ) ∧
      result.error ≤ tau/16 :=
  sourceReferenceTransition_phase_error v hv hu hp source hs m1 m2 hm1 hm2 ⟨h1,h2⟩ (Metric.closedBall c radius)
    hB mu hm hg hoff eta x y z tau he he1 hmargin hx hy hz htransition ht

-- Actual complex Taylor prefixes, including the zero case, signed inputs
-- and the first excluded term. These approximations are deliberately nonunit.
example : rationalCis 0 1=⟨(1,0),0,1⟩ ∧
    rationalCis (1/2) (1/8)=⟨(7/8,23/48),1/192,4⟩ ∧
    rationalCis (-1/2) (1/8)=⟨(7/8,-23/48),1/192,4⟩ := by decide +kernel
example : cisHalvings (1/2)=0 ∧ cisHalvings (1/2+1/1024)=1 ∧ cisHalvings (-7)=4 := by decide +kernel
example : (rationalCis (1/2) (1/8)).value.1^2+(rationalCis (1/2) (1/8)).value.2^2≠1 := by decide +kernel

/-- info: true -/
#guard_msgs in
#eval let r := rationalCis 7 (1/128)
  decide ((⌊r.value.1*10^12⌋,⌊r.value.2*10^12⌋,⌊r.error*10^12⌋)=(754048869156,657038751317,311708951))

/-- info: true -/
#guard_msgs in
#eval let r := rationalCis (-7) (1/128)
  decide ((⌊r.value.1*10^12⌋,⌊r.value.2*10^12⌋,⌊r.error*10^12⌋)=(754048869156,-657038751318,311708951))

-- The real quaternion norm is the complex Euclidean norm, with no sqrt(2)
-- coordinate factor. The target axis and actual trig phase are literal.
example (x tau : ℚ) (ht : 0<tau) (ht1 : tau ≤ 1) :
    ‖rationalQuaternionCast (rationalCircleQuaternion (rationalCis x tau).value)-
      (Real.cos (x : ℝ) • (1 : Quaternion ℝ)+Real.sin (x : ℝ) • expectedAxis)‖ ≤
        ((rationalCis x tau).error : ℝ) := by
  simpa only [phase,iAxis,expectedAxis] using rationalCis_quaternion_error x tau ht ht1

private def mixedConstantSource (_label : (Fin 3 → ℚ) × ℕ) : RationalSpinSample := (![3/5,4/5,0],0)
private def negativePoleSource (_label : (Fin 3 → ℚ) × ℕ) : RationalSpinSample := (![-1,0,0],0)

-- All actual value branches execute on full-domain constant spin callbacks.
-- Honest loose positive bounds exercise transport and the transition despite
-- zero true derivatives. The transition returns a finer nonunit seed.
/-- info: true -/
#guard_msgs in
#eval
  let value := fun (source : (Fin 3 → ℚ) × ℕ → RationalSpinSample) (m1 m2 eta : ℚ) (a : Fin 3 → ℚ) (tau : ℚ) =>
    (sourceReferenceValue source m1 m2 eta a tau).map (fun q => (q.re,q.imI,q.imJ,q.imK))
  let low : ℚ × ℚ × ℚ × ℚ := (915/1024,0,0,-2048/4575)
  let high : ℚ × ℚ × ℚ × ℚ := (1831/2048,0,0,-4096/9155)
  decide (value mixedConstantSource 0 0 (1/8) ![1/2,1/2,1/2] (1/4)=some low ∧
    value mixedConstantSource (1/4096) 0 (1/8) ![15/16,1/2,1/2] (1/4)=some low ∧
    value mixedConstantSource (1/4096) 0 (1/8) ![1/2,1/8,1/2] (1/4)=some low ∧
    value mixedConstantSource (1/4096) 0 (1/8) ![31/32,1/2,1/2] (1/4)=some low ∧
    value mixedConstantSource (1/4096) 0 (1/8) ![91/96,1/2,1/2] (1/4)=some high ∧
    value negativePoleSource (1/4096) 0 (1/8) ![91/96,1/2,1/2] (1/4)=some (0,0,1,0))

/-- info: true -/
#guard_msgs in
#eval match sourceReferenceValueFromGap mixedConstantSource (1/4096) 0 2 ![91/96,1/2,1/2] (1/4) with
  | none => false
  | some q => decide ((q.re,q.imI,q.imJ,q.imK)=(1831/2048,0,0,-4096/9155))

-- Complete literal original-input consumer for the finite value program.
-- The output is an actual rational quaternion, not an exact-phase decoder.
-- No lift/reference/phase/elementary oracle or unknown-lift bound is supplied.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ a, ‖v a‖=1) (hp : IsPeriodicField v)
    (source : (Fin 3 → ℚ) × ℕ → RationalSpinSample)
    (hs : ∀ (a : Fin 3 → ℚ) (b : ℕ), (∀ j, 0 ≤ (a j : ℝ) ∧ (a j : ℝ) ≤ 2*Real.pi) →
      (∀ j, |((source (a,b)).1 j : ℝ)-v (WithLp.toLp 2 (fun i => (a i : ℝ))) j| ≤ (2^b : ℝ)⁻¹) ∧
      (∀ j, |((source (a,b)).2 j : ℝ)-fderiv ℝ v (WithLp.toLp 2 (fun i => (a i : ℝ)))
        (EuclideanSpace.single 0 1) j| ≤ (2^b : ℝ)⁻¹))
    (m1 m2 : ℚ) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2)
    (h1 : ∀ a, (∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi) → ∀ j,
      ‖fderiv ℝ v a (EuclideanSpace.single j 1)‖ ≤ (m1 : ℝ))
    (h2 : ∀ a, (∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi) → ∀ j,
      ‖fderiv ℝ (fun w => fderiv ℝ v w (EuclideanSpace.single 0 1)) a (EuclideanSpace.single j 1)‖ ≤ (m2 : ℝ))
    (c : EuclideanSpace ℝ (Fin 3)) (radius : ℝ) (gap : ℚ) (hg0 : 0<gap)
    (hB : ∀ a ∈ Metric.closedBall c radius, ∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi)
    (hg : ∀ a ∈ Metric.closedBall c radius, ∀ b,
      ((∀ i, 0 ≤ b i ∧ b i ≤ 2*Real.pi) ∧ (∃ i, b i=0 ∨ b i=2*Real.pi)) → (gap : ℝ) ≤ ‖a-b‖)
    (hoff : ∀ a b, (∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi) → (∀ i, 0 ≤ b i ∧ b i ≤ 2*Real.pi) →
      a ∉ Metric.closedBall c radius → b ∉ Metric.closedBall c radius → v a=v b)
    (a : Fin 3 → ℚ) (ha : ∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ 1)
    (tau : ℚ) (ht : 0<tau) (ht1 : tau ≤ 1) :
    ∃ q : Quaternion ℚ, sourceReferenceValueFromGap source m1 m2 gap a tau=some q ∧
      ‖rationalQuaternionCast q-periodicReference v hv (rescaledOriginSeed v source m1 m2)
        (rescaledOriginSeed_spec v hu source hs m1 m2).1 ((2*Real.pi)*(referenceUnitCollar gap : ℝ))
        ((2*Real.pi) • WithLp.toLp 2 (fun i => (a i : ℝ)))‖ ≤ (tau : ℝ) :=
  sourceReferenceValueFromGap_error v hv hu hp source hs m1 m2 hm1 hm2 ⟨h1,h2⟩ (Metric.closedBall c radius) hB gap hg0 hg hoff
    a ha tau ht ht1

-- Literal positive half-factor with two independent source directions.
example : spinCurvatureValue (expectedSpinVector (WithLp.toLp 2 ![1,0,0]))
    (expectedSpinVector (WithLp.toLp 2 ![0,2,0]))
    (expectedSpinVector (WithLp.toLp 2 ![0,0,3]))=3 := by
  norm_num [spinCurvatureValue,expectedSpinVector,Matrix.cons_val_succ]

-- Dropping the normal correction for arbitrary packets gives a different
-- result: the exact density is 8, whereas the unit/tangent shortcut is 4.
private def curvatureQ : Quaternion ℝ := ⟨1,1,0,0⟩
private def curvatureV : Quaternion ℝ := ⟨1,0,1,0⟩
private def curvatureW : Quaternion ℝ := ⟨0,1,0,1⟩
example :
    spinCurvatureValue (hopf curvatureQ)
      (hopfDifferential curvatureQ curvatureV)
      (hopfDifferential curvatureQ curvatureW)=8 ∧
    2*inner ℝ (expectedAxis*curvatureV) curvatureW=4 := by
  norm_num [spinCurvatureValue,hopf,hopfDifferential,iAxis,expectedAxis,Quaternion.inner_def,
    curvatureQ,curvatureV,curvatureW, pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def]

-- No unit or tangency promise is imposed on a,b,c in this literal contract.
example (s ds dt a b c : Quaternion ℝ) (M e : ℝ)
    (hM : 0 ≤ M) (he : 0 ≤ e) (he1 : e ≤ 1/64)
    (hs : ‖s‖=1) (hds : ‖ds‖ ≤ M) (hdt : ‖dt‖ ≤ M)
    (ha : ‖a-s‖ ≤ 2*e) (hb : ‖b-ds‖ ≤ 2*e) (hc : ‖c-dt‖ ≤ 2*e) :
    |-(a*b*c).re/2-(-(s*ds*dt).re/2)| ≤ 2*e*(M+1)^2 :=
  spinCurvatureValue_packet_error s ds dt a b c M e hM he he1 hs hds hdt ha hb hc

-- Complete original-source/closed-ball consumer. Its reference is produced,
-- and the target expands actual Frechet derivatives on both sides.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ a, ‖v a‖=1) (hp : IsPeriodicField v)
    (source : (Fin 3 → ℚ) × ℕ → RationalSpinSample)
    (hs : ∀ (a : Fin 3 → ℚ) (b : ℕ), (∀ j, 0 ≤ (a j : ℝ) ∧ (a j : ℝ) ≤ 2*Real.pi) →
      (∀ j, |((source (a,b)).1 j : ℝ)-v (WithLp.toLp 2 (fun i => (a i : ℝ))) j| ≤ (2^b : ℝ)⁻¹) ∧
      (∀ j, |((source (a,b)).2 j : ℝ)-fderiv ℝ v (WithLp.toLp 2 (fun i => (a i : ℝ)))
        (EuclideanSpace.single 0 1) j| ≤ (2^b : ℝ)⁻¹))
    (m1 m2 : ℚ) (c : EuclideanSpace ℝ (Fin 3)) (radius : ℝ) (gap : ℚ) (hg0 : 0<gap)
    (hB : ∀ a ∈ Metric.closedBall c radius, ∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi)
    (hg : ∀ a ∈ Metric.closedBall c radius, ∀ b,
      ((∀ i, 0 ≤ b i ∧ b i ≤ 2*Real.pi) ∧ (∃ i, b i=0 ∨ b i=2*Real.pi)) → (gap : ℝ) ≤ ‖a-b‖)
    (hoff : ∀ a b, (∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi) → (∀ i, 0 ≤ b i ∧ b i ≤ 2*Real.pi) →
      a ∉ Metric.closedBall c radius → b ∉ Metric.closedBall c radius → v a=v b)
    (eta : ℚ) (he : 0<eta) (hmargin : 7*(eta : ℝ) ≤ (gap : ℝ)/2)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    let r := sourcePeriodicReference v hv hu source hs m1 m2 eta
    let vi := fderiv ℝ v x (EuclideanSpace.single i 1)
    let vj := fderiv ℝ v x (EuclideanSpace.single j 1)
    fderiv ℝ (fun y => inner ℝ (expectedAxis*r y) (fderiv ℝ r y (EuclideanSpace.single j 1)))
        x (EuclideanSpace.single i 1)-
      fderiv ℝ (fun y => inner ℝ (expectedAxis*r y) (fderiv ℝ r y (EuclideanSpace.single i 1)))
        x (EuclideanSpace.single j 1)=
      (v x 0*(vi 1*vj 2-vi 2*vj 1)+v x 1*(vi 2*vj 0-vi 0*vj 2)+v x 2*(vi 0*vj 1-vi 1*vj 0))/2 := by
  have h := sourcePeriodicReference_curvature v hv hu hp source hs m1 m2 eta he
    (Metric.closedBall c radius) hB gap (by exact_mod_cast hg0) hg hoff hmargin x i j
  rw [sourceCurvature,spinCurvatureValue_components] at h
  exact h

-- Independent Fubini/one-dimensional moment check of the physical
-- volume and normalization, using a nonzero coordinate rather than zero.
private theorem boxCoordinateMoment (a : ℝ) (ha : 0 ≤ a) :
    (∫ x : Fin 3 → ℝ in Set.Icc 0 (fun _ => a), x 0)=a^4/2 := by
  let g : Fin 3 → ℝ → ℝ := fun j => if j=0 then id else fun _ => 1
  have hprod (x : Fin 3 → ℝ) : (∏ j, g j (x j))=x 0 := by
    simp [g,Fin.prod_univ_three]
  have hfirst : (∫ x : ℝ in Set.Icc 0 a, x)=a^2/2 := by
    have h := integral_id (a := (0 : ℝ)) (b := a)
    rw [intervalIntegral.integral_of_le ha,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc] at h
    simpa using h
  have hone : (∫ _x : ℝ in Set.Icc 0 a, (1 : ℝ))=a := by
    simp [MeasureTheory.Measure.real,Real.volume_Icc,ha]
  have h := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin 3 => MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) a)) g
  simp only [hprod] at h
  rw [← MeasureTheory.Measure.restrict_pi_pi,← MeasureTheory.volume_pi] at h
  have hbox : Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) a)=Set.Icc 0 (fun _ => a) := by
    ext x
    simp only [Set.mem_pi,Set.mem_univ,forall_const,Set.mem_Icc,Pi.le_def]
    constructor
    · intro hx
      exact ⟨fun j => (hx j).1,fun j => (hx j).2⟩
    · rintro ⟨h0,h1⟩ j
      exact ⟨h0 j,h1 j⟩
  rw [hbox] at h
  calc
    _ = _ := h
    _ = a^4/2 := by
      simp [g,Fin.prod_univ_three,hfirst,hone]
      ring

example : unitCubeIntegral (fun u => u 0)=(1 : ℝ)/2 := by
  simpa [unitCubeIntegral] using boxCoordinateMoment 1 zero_le_one

example : physicalCubeMean (fun x => x 0)=physicalPeriod/2 ∧
    unitCubeIntegral (fun u => (physicalPeriod • u) 0)=physicalPeriod/2 := by
  have hp : physicalCubeMean (fun x => x 0)=physicalPeriod/2 := by
    change (∫ x : Fin 3 → ℝ in Set.Icc 0 (fun _ => physicalPeriod), x 0)/physicalPeriod^3=_
    rw [boxCoordinateMoment physicalPeriod physicalPeriod_pos.le]
    field_simp [physicalPeriod_pos.ne']
  exact ⟨hp,(physicalCubeMean_scale (fun x => x 0)).symm.trans hp⟩

example : physicalCubeMean (fun _ => (3 : ℝ)/5)=3/5 := physicalCubeMean_const _

-- Complete original-input consumer, with the actual Euclidean volume,
-- source derivatives, and physical and unit normalization expanded.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ a, ‖v a‖=1) (hp : IsPeriodicField v)
    (source : (Fin 3 → ℚ) × ℕ → RationalSpinSample)
    (hs : ∀ (a : Fin 3 → ℚ) (b : ℕ), (∀ j, 0 ≤ (a j : ℝ) ∧ (a j : ℝ) ≤ 2*Real.pi) →
      (∀ j, |((source (a,b)).1 j : ℝ)-v (WithLp.toLp 2 (fun i => (a i : ℝ))) j| ≤ (2^b : ℝ)⁻¹) ∧
      (∀ j, |((source (a,b)).2 j : ℝ)-fderiv ℝ v (WithLp.toLp 2 (fun i => (a i : ℝ)))
        (EuclideanSpace.single 0 1) j| ≤ (2^b : ℝ)⁻¹))
    (m1 m2 : ℚ) (c : EuclideanSpace ℝ (Fin 3)) (radius : ℝ) (gap : ℚ) (hg0 : 0<gap)
    (hB : ∀ a ∈ Metric.closedBall c radius, ∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi)
    (hg : ∀ a ∈ Metric.closedBall c radius, ∀ b,
      ((∀ i, 0 ≤ b i ∧ b i ≤ 2*Real.pi) ∧ (∃ i, b i=0 ∨ b i=2*Real.pi)) → (gap : ℝ) ≤ ‖a-b‖)
    (hoff : ∀ a b, (∀ i, 0 ≤ a i ∧ a i ≤ 2*Real.pi) → (∀ i, 0 ≤ b i ∧ b i ≤ 2*Real.pi) →
      a ∉ Metric.closedBall c radius → b ∉ Metric.closedBall c radius → v a=v b)
    (eta : ℚ) (he : 0<eta) (hmargin : 7*(eta : ℝ) ≤ (gap : ℝ)/2)
    (i j : Fin 3) (hij : i≠j) :
    let r := sourcePeriodicReference v hv hu source hs m1 m2 eta
    let S := fun u : EuclideanSpace ℝ (Fin 3) => v ((2*Real.pi) • u)
    let vi := fun x => fderiv ℝ v x (EuclideanSpace.single i 1)
    let vj := fun x => fderiv ℝ v x (EuclideanSpace.single j 1)
    (∫ x : EuclideanSpace ℝ (Fin 3) in {x | ∀ k, 0 ≤ x k ∧ x k ≤ 2*Real.pi},
      inner ℝ (expectedAxis*r x) (fderiv ℝ r x (EuclideanSpace.single j 1)) ∂MeasureTheory.volume)/
        (2*Real.pi)^3 =
      -(∫ x : EuclideanSpace ℝ (Fin 3) in {x | ∀ k, 0 ≤ x k ∧ x k ≤ 2*Real.pi},
        x i*(v x 0*(vi x 1*vj x 2-vi x 2*vj x 1)+
             v x 1*(vi x 2*vj x 0-vi x 0*vj x 2)+
             v x 2*(vi x 0*vj x 1-vi x 1*vj x 0))/2 ∂MeasureTheory.volume)/(2*Real.pi)^3 ∧
    (∫ x : EuclideanSpace ℝ (Fin 3) in {x | ∀ k, 0 ≤ x k ∧ x k ≤ 2*Real.pi},
      inner ℝ (expectedAxis*r x) (fderiv ℝ r x (EuclideanSpace.single j 1)) ∂MeasureTheory.volume)/
        (2*Real.pi)^3 =
      -(∫ a : Fin 3 → ℝ in Set.Icc 0 (fun _ => (1 : ℝ)),
        (WithLp.toLp 2 a) i*spinCurvatureValue (expectedSpinVector (S (WithLp.toLp 2 a)))
          (expectedSpinVector (fderiv ℝ S (WithLp.toLp 2 a) (EuclideanSpace.single i 1)))
          (expectedSpinVector (fderiv ℝ S (WithLp.toLp 2 a) (EuclideanSpace.single j 1)))
          ∂MeasureTheory.volume)/(2*Real.pi) := by
  have hphys := sourcePeriodicReference_mean v hv hu hp source hs m1 m2 eta he (Metric.closedBall c radius)
    hB gap (by exact_mod_cast hg0) hg hoff hmargin i j hij
  have hunit := sourcePeriodicReference_unit_mean v hv hu hp source hs m1 m2 eta he (Metric.closedBall c radius)
    hB gap (by exact_mod_cast hg0) hg hoff hmargin i j hij
  constructor
  · simp only [physicalCubeMean,physicalCubeIntegral_eq_volume,sourceCurvature,spinCurvatureValue_components] at hphys
    simpa only [physicalPeriod,InFundamentalCube,connection,connectionValue,spatialPartial,iAxis,expectedAxis,
      neg_div,mul_div_assoc] using hphys
  · simp only [physicalCubeMean,physicalCubeIntegral_eq_volume] at hunit
    exact hunit

-- The finite selector tests the actual rational candidates, including equality
-- at the strict margin guard; no unknown real floor is evaluated.
example : selectMeanCell 0 (1/64)=⟨-1/2,0,31/64⟩ := by decide +kernel
example : (selectMeanCell (1/8) 0).shift=-1/2 ∧
    (selectMeanCell (1/8) 0).winding=0 := by decide +kernel
example : (selectMeanCell (7/8) 0).shift=-1/2 ∧
    (selectMeanCell (7/8) 0).winding=-1 := by decide +kernel

example (mid radius : Fin 3 → ℚ) (hr : ∀ j, radius j ≤ 1/64)
    (mu : Fin 3 → ℝ) (hm : ∀ j, |mu j-(mid j : ℝ)| ≤ (radius j : ℝ)) :
    (∀ j, ((selectMeanSector mid radius j).shift : ℝ)+1/8 <
        mu j+((selectMeanSector mid radius j).winding : ℝ) ∧
      mu j+((selectMeanSector mid radius j).winding : ℝ) <
        ((selectMeanSector mid radius j).shift : ℝ)+7/8) ∧
    ∀ n : Fin 3 → ℤ,
      (∀ j, ((selectMeanSector mid radius j).shift : ℝ)+1/8 < mu j+(n j : ℝ) ∧
        mu j+(n j : ℝ) < ((selectMeanSector mid radius j).shift : ℝ)+7/8) →
      n=fun j => (selectMeanSector mid radius j).winding := by
  exact selectMeanSector_correct mid radius (fun j => by linarith [hr j]) mu hm

-- Literal original all-direction contract. The second-bound hypothesis covers
-- all ordered mixed partials; it is not merely the legacy Dx interface.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (source : (((Fin 3 → ℚ) × (Fin 3 → ℕ)) × ℕ) → (Fin 3 → ℚ))
    (hs : ∀ (a : Fin 3 → ℚ) (b : ℕ), (∀ j, 0 ≤ (a j : ℝ) ∧ (a j : ℝ) ≤ 2*Real.pi) →
      (∀ j, |(source ((a,0),b) j : ℝ)-v (WithLp.toLp 2 (fun i => (a i : ℝ))) j| ≤ (2^b : ℝ)⁻¹) ∧
      (∀ i j, |(source ((a,fun k => if k=i then 1 else 0),b) j : ℝ)-
        fderiv ℝ v (WithLp.toLp 2 (fun k => (a k : ℝ))) (EuclideanSpace.single i 1) j| ≤ (2^b : ℝ)⁻¹))
    (m1 m2 : ℚ) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2)
    (hb : (∀ x, (∀ k, 0 ≤ x k ∧ x k ≤ 2*Real.pi) → ∀ j,
        ‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ ≤ (m1 : ℝ)) ∧
      (∀ i x, (∀ k, 0 ≤ x k ∧ x k ≤ 2*Real.pi) → ∀ j,
        ‖fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1)‖ ≤ (m2 : ℝ)))
    (a : Fin 3 → ℚ) (ha : ∀ j, (a j : ℝ) ∈ Set.Icc 0 1) (b : ℕ) :
    ∀ i, ‖firstJetPacketVector (b+2) ((roundedSourceFirstJet source m1 m2 a b).2 i)-
        (2*Real.pi) • fderiv ℝ v ((2*Real.pi) • WithLp.toLp 2 (fun k => (a k : ℝ)))
          (EuclideanSpace.single i 1)‖ ≤ 2*(2^b : ℝ)⁻¹ :=
  (roundedSourceFirstJet_error v hv source hs m1 m2 hm1 hm2 hb a ha b).2

-- At the maximum-radius guard equality both edge cases must use the overlap.
example : (selectMeanCell (5/32) (1/32)).shift=-1/2 ∧
    (selectMeanCell (27/32) (1/32)).shift=-1/2 := by decide +kernel
example : (selectMeanCell (-1000000) (1/64)).winding=1000000 := by decide +kernel

-- Decoder-only example: distinct y/z answers cannot be replaced by Dx.
-- This is finite execution data, not a claim that these data define a unit spin.
example : firstJetPacketOfAnswerTuple 6 2
    [![0,0,1], ![1,0,0], ![0,2,0], ![0,0,3]] =
      some (![0,0,4], ![![24,0,0], ![0,48,0], ![0,0,72]]) := by decide +kernel
example : firstJetPacketOfAnswerTuple 6 2 [![0,0,1], ![1,0,0], ![0,2,0]]=none := rfl

example (source : RationalJetSource) (m1 m2 : ℚ) (a : Fin 3 → ℚ) (b : ℕ) :
    firstJetPacketOfAnswerTuple (periodLower (b+2+rescaleSourceOverhead m1 m2)) (b+2)
      ((sourceFirstJetSchedule m1 m2 a b).map source) =
        some (roundedSourceFirstJet source m1 m2 a b) :=
  sourceFirstJetExecution_eq source m1 m2 a b

example : firstJetPacketOfAnswerTuple 6 2
    [![0,0,1], ![1,0,0], ![0,2,0], ![0,0,3], ![1,1,1]]=none := rfl

-- Nonunit value and nontangent derivative packets retain the producer's
-- half triple product and its antisymmetry; no normalization is inserted.
example : firstJetPacketCurvature 0
    (![2,0,0], ![![1,3,0], ![1,0,4], ![0,0,0]]) 0 1=12 := by decide +kernel
example : firstJetPacketCurvature 0
    (![2,0,0], ![![1,3,0], ![1,0,4], ![0,0,0]]) 1 0=-12 := by decide +kernel

example : firstJetPacketCurvature 2
    (![4,0,0], ![![4,4,0], ![4,0,4], ![0,0,0]]) 0 1=1/2 := by decide +kernel
example : firstJetPacketCurvature 2
    (![4,0,0], ![![4,4,0], ![4,0,4], ![0,0,0]]) 1 0=-1/2 := by decide +kernel
example : meanLeftSum 2 (fun x => x)=1/4 := by norm_num [meanLeftSum,Finset.sum_range_succ]
example (N : ℕ) (hN : 0<N) :
    |(∫ x in (0 : ℝ)..1, x)-meanLeftSum N (fun x => x)| ≤ 1/(N : ℝ) := by
  apply meanLeftSum_error N hN (fun x => x) continuous_id 1 (by norm_num)
  intro x _ y _
  simp

-- The same midpoint can select different integer sectors if the radius is
-- retuned. This is why the actual frame must lock preprocessing before epsilon.
example : (selectMeanCell (7/8-1/1024) (1/64)).winding=-1 ∧
    (selectMeanCell (7/8-1/1024) (1/4096)).winding=0 := by decide +kernel

-- Full original-input consumer of the same successful four-answer execution
-- and its density, with the positive half triple product expanded independently.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ x, ‖v x‖=1)
    (source : (((Fin 3 → ℚ) × (Fin 3 → ℕ)) × ℕ) → (Fin 3 → ℚ))
    (hs : ∀ (a : Fin 3 → ℚ) (b : ℕ), (∀ j, 0 ≤ (a j : ℝ) ∧ (a j : ℝ) ≤ 2*Real.pi) →
      (∀ j, |(source ((a,0),b) j : ℝ)-v (WithLp.toLp 2 (fun i => (a i : ℝ))) j| ≤ (2^b : ℝ)⁻¹) ∧
      (∀ i j, |(source ((a,fun k => if k=i then 1 else 0),b) j : ℝ)-
        fderiv ℝ v (WithLp.toLp 2 (fun k => (a k : ℝ))) (EuclideanSpace.single i 1) j| ≤ (2^b : ℝ)⁻¹))
    (m1 m2 : ℚ) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2)
    (hb : (∀ x, (∀ k, 0 ≤ x k ∧ x k ≤ 2*Real.pi) → ∀ j,
        ‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ ≤ (m1 : ℝ)) ∧
      (∀ i x, (∀ k, 0 ≤ x k ∧ x k ≤ 2*Real.pi) → ∀ j,
        ‖fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1)‖ ≤ (m2 : ℝ)))
    (a : Fin 3 → ℚ) (ha : ∀ j, (a j : ℝ) ∈ Set.Icc 0 1) (b : ℕ)
    (hbprec : (2^b : ℝ)⁻¹ ≤ 1/64) :
    ∃ packet, sourceFirstJetExecution source m1 m2 a b=some packet ∧
      ∀ i j,
        let x := (2*Real.pi) • WithLp.toLp 2 (fun k => (a k : ℝ))
        let vi := (2*Real.pi) • fderiv ℝ v x (EuclideanSpace.single i 1)
        let vj := (2*Real.pi) • fderiv ℝ v x (EuclideanSpace.single j 1)
        |(firstJetPacketCurvature (b+2) packet i j : ℝ)-
          (v x 0*(vi 1*vj 2-vi 2*vj 1)+v x 1*(vi 2*vj 0-vi 0*vj 2)+
            v x 2*(vi 0*vj 1-vi 1*vj 0))/2| ≤ 2*(2^b : ℝ)⁻¹*(7*(m1 : ℝ)+1)^2 := by
  obtain ⟨packet,hex,herr⟩ := sourceFirstJetCurvatureExecution_correct v hv hu source hs m1 m2 hm1 hm2 hb a ha b hbprec
  refine ⟨packet,hex,?_⟩
  intro i j
  have h := herr i j
  rw [sourceCurvature_unit_value v hv] at h
  simpa only [spinCurvatureValue_components,physicalPeriod,rationalSpatialPoint] using h

example (m1 m2 : ℚ) (a : Fin 3 → ℚ) (b : ℕ)
    (ha : ∀ j, (a j : ℝ) ∈ Set.Icc 0 1) :
    (sourceFirstJetSchedule m1 m2 a b).length=4 ∧
      ∀ q ∈ sourceFirstJetSchedule m1 m2 a b,
        ∀ j, 0 ≤ (q.1.1 j : ℝ) ∧ (q.1.1 j : ℝ) ≤ 2*Real.pi := by
  exact ⟨sourceFirstJetSchedule_length m1 m2 a b,sourceFirstJetSchedule_legal m1 m2 a b ha⟩

-- Independent tensor type, with all cube bounds and the L1 modulus expanded.
example (N : ℕ) (hN : 0<N) (f : ℝ × ℝ × ℝ → ℝ) (hf : Continuous f)
    (D : ℝ) (hD : 0 ≤ D)
    (hlip : ∀ p q,
      (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2.1 ∧ p.2.1 ≤ 1) ∧ (0 ≤ p.2.2 ∧ p.2.2 ≤ 1) →
      (0 ≤ q.1 ∧ q.1 ≤ 1) ∧ (0 ≤ q.2.1 ∧ q.2.1 ≤ 1) ∧ (0 ≤ q.2.2 ∧ q.2.2 ≤ 1) →
      |f p-f q| ≤ D*(|p.1-q.1|+|p.2.1-q.2.1|+|p.2.2-q.2.2|)) :
    |(∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f (x,y,z))-
      (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range N,
        f ((k : ℝ)/(N : ℝ),(l : ℝ)/(N : ℝ),(m : ℝ)/(N : ℝ)))/(N : ℝ)^3| ≤ 3*D/(N : ℝ) := by
  have h := meanTensorLeftSum_error N hN f hf D hD hlip
  simpa only [meanTensorIntegral,meanTensorLeftSum_eq] using h

example : meanTensorLeftSum 2 (fun p => p.1+p.2.1+p.2.2)=3/4 := by
  norm_num [meanTensorLeftSum,meanLeftSum,Finset.sum_range_succ]

-- A nonconstant periodic scalar with nonzero face values; flatness is unavailable.
private def nonflatPeriodicScalar (x : SpatialPoint) : ℝ := Real.cos (x 0)+2
private theorem nonflatPeriodicScalar_smooth : ContDiff ℝ ∞ nonflatPeriodicScalar := by
  unfold nonflatPeriodicScalar
  fun_prop
private theorem nonflatPeriodicScalar_periodic : IsPeriodicField nonflatPeriodicScalar := by
  intro x n
  change Real.cos (x 0+physicalPeriod*(n 0 : ℝ))+2=Real.cos (x 0)+2
  rw [show physicalPeriod*(n 0 : ℝ)=(n 0 : ℝ)*(2*Real.pi) by rw [physicalPeriod]; ring,
    Real.cos_add_int_mul_two_pi]

example (i : Fin 3) :
    physicalCubeIntegral (fun x => fderiv ℝ nonflatPeriodicScalar x (EuclideanSpace.single i 1))=0 ∧
      nonflatPeriodicScalar 0=3 := by
  exact ⟨physicalCubeIntegral_partial_periodic _ nonflatPeriodicScalar_smooth
    nonflatPeriodicScalar_periodic i,by norm_num [nonflatPeriodicScalar]⟩

example (n : Fin 3 → ℤ) (q0 : Quaternion ℝ) (j : Fin 3) :
    IsPeriodicField (fun x => connection (windingLift n q0) x j) :=
  periodicField_connection _ (contDiff_windingLift n q0) (windingLift_periodic n q0) j

-- The source-identity's raw Pi cube integral and the actual scalar tensor
-- integral have the same measure, coordinate order, and mass one.
example (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : Continuous f) :
    (∫ u in Set.Icc (0 : Fin 3 → ℝ) 1, f (WithLp.toLp 2 u))=
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
        f (WithLp.toLp 2 ![x,y,z]) := unitCubeIntegral_eq_tensor f hf

example : unitCubeIntegral (fun _ => (1 : ℝ))=1 := by
  rw [unitCubeIntegral_eq_tensor _ continuous_const]
  norm_num [meanTensorIntegral]

-- A literal actual-derivative consumer: no normalized derivative bound or
-- source moment error is smuggled into the hypotheses.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ x, ‖v x‖=1) (m1 m2 : ℝ) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2)
    (hb : (∀ x, (∀ k, 0 ≤ x k ∧ x k ≤ 2*Real.pi) → ∀ j,
        ‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ ≤ m1) ∧
      (∀ i x, (∀ k, 0 ≤ x k ∧ x k ≤ 2*Real.pi) → ∀ j,
        ‖fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1)‖ ≤ m2))
    (i j : Fin 3) (N : ℕ) (hN : 0<N) :
    let moment := fun u : EuclideanSpace ℝ (Fin 3) =>
      let x := (2*Real.pi) • u
      let di := (2*Real.pi) • fderiv ℝ v x (EuclideanSpace.single i 1)
      let dj := (2*Real.pi) • fderiv ℝ v x (EuclideanSpace.single j 1)
      u i*(v x 0*(di 1*dj 2-di 2*dj 1)+v x 1*(di 2*dj 0-di 0*dj 2)+
        v x 2*(di 0*dj 1-di 1*dj 0))/2
    |(∫ u in Set.Icc (0 : Fin 3 → ℝ) 1, moment (WithLp.toLp 2 u))-
      (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range N,
        moment (WithLp.toLp 2 ![(k : ℝ)/(N : ℝ),(l : ℝ)/(N : ℝ),(m : ℝ)/(N : ℝ)]))/(N : ℝ)^3| ≤
      3*((7*m1)^2/2+(7*m1)*(49*m2))/(N : ℝ) := by
  dsimp only
  have h := unitSourceMoment_quadrature_error v hv hu m1 m2 hm1 hm2 hb i j N hN
  simp only [unitCubeIntegral,meanTensorLeftSum_eq,sourceCurvatureMoment,
    sourceCurvature_unit_value v hv,spinCurvatureValue_components,meanTensorSpatial,physicalPeriod] at h
  simpa only [mul_div_assoc, Pi.one_def] using h

example : meanTensorSpatial (1/4,1/2,3/4)=
    (WithLp.toLp 2 ![1/4,1/2,3/4] : EuclideanSpace ℝ (Fin 3)) := rfl

example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (u : EuclideanSpace ℝ (Fin 3)) (i k : Fin 3) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => v ((2*Real.pi) • z)) y
      (EuclideanSpace.single i 1)) u (EuclideanSpace.single k 1)=
      (2*Real.pi)^2 • fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single i 1))
        ((2*Real.pi) • u) (EuclideanSpace.single k 1) := by
  have h := sourcePhysicalSecond_unitCoordinateSpin v hv u i k
  unfold sourcePhysicalPartial unitCoordinateSpin physicalPeriod at h
  simpa only [pow_two] using h

-- A determinant without the tangency premises can be nonzero. Thus the
-- cubic-term deletion cannot be generalized to arbitrary noisy packets.
example : spinCurvatureValue (spinOfVector (WithLp.toLp 2 ![1,0,0]))
    (spinOfVector (WithLp.toLp 2 ![0,1,0])) (spinOfVector (WithLp.toLp 2 ![0,0,1]))=1/2 := by
  norm_num [spinCurvatureValue_components]

-- Nonunit/non-tangent answers detect the cyclic axis, sign and index weight.
example : sourceMeanDecode 1 0 [(1,2,3)]
    [![2,0,0], ![0,1,0], ![0,0,1], ![0,1,0]]=some ![4,-6,0] := by decide +kernel

example : sourceMeanDecode 1 0 [(1,2,3),(0,1,2)]
    [![2,0,0], ![0,1,0], ![0,0,1], ![0,1,0],
     ![2,0,0], ![0,1,0], ![0,0,1], ![0,1,0]]=some ![6,-10,0] := by decide +kernel

example : sourceMeanDecode 1 0 [(1,2,3),(0,1,2)]
    [![2,0,0], ![0,1,0], ![0,0,1], ![0,1,0], ![2,0,0], ![0,1,0], ![0,0,1]]=none := rfl

example : sourceMeanDecode 1 0 [(1,2,3)]
    [![2,0,0], ![0,1,0], ![0,0,1], ![0,1,0], ![0,0,0]]=none := rfl

example (m1 m2 : ℚ) (N b : ℕ) (hN : 0<N) :
    (sourceMeanSchedule m1 m2 N b).length=4*N^3 ∧
      ∀ label ∈ sourceMeanSchedule m1 m2 N b,
        ∀ i, 0 ≤ (label.1.1 i : ℝ) ∧ (label.1.1 i : ℝ) ≤ 2*Real.pi :=
  ⟨sourceMeanSchedule_length m1 m2 N b,sourceMeanSchedule_legal m1 m2 N b hN⟩

example (m1 m2 : ℚ) (N b : ℕ) :
    ∀ label ∈ sourceMeanSchedule m1 m2 N b,
      label.2=b+2+rescaleSourceOverhead m1 m2 ∧ (∑ i : Fin 3, label.1.2 i) ≤ 1 :=
  sourceMeanSchedule_request_domain m1 m2 N b

-- The actual source callback is evaluated on this schedule, and exactly
-- these answers drive the decoder. The schedule is not an unrelated count.
example (source : RationalJetSource) (m1 m2 : ℚ) (N b : ℕ) :
    sourceMeanIntegerExecution source m1 m2 N b=
      sourceMeanDecode (periodLower (b+2+rescaleSourceOverhead m1 m2)) (b+2)
        (sourceMeanGrid N) ((sourceMeanSchedule m1 m2 N b).map source) := rfl

example (N p : ℕ) (hN : 0<N) (packets : SourceMeanIndex → RationalFirstJetPacket) (j : Fin 3) :
    (((((sourceMeanGrid N).map (fun index => sourceMeanContribution index (packets index))).sum) j : ℤ) : ℚ)/
      ((N : ℚ)^4*2^(3*p+1))=
      -(∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ((sourceMeanIndexCoord (k,l,m) (j+1) : ℚ)/(N : ℚ))*
          firstJetPacketCurvature p (packets (k,l,m)) (j+1) j)/(N : ℚ)^3 := by
  simpa only [sourceMeanPacketAverage,sourceMeanUnitPoint,sourceMeanMomentAxis,neg_div] using
    sourceMeanAccumulator_div N p hN packets j

example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ x, ‖v x‖=1) (source : RationalJetSource) (hs : OriginalFirstJetAccurate v source)
    (m1 m2 : ℚ) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2)
    (hb : (∀ x, (∀ k, 0 ≤ x k ∧ x k ≤ 2*Real.pi) → ∀ j,
        ‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ ≤ (m1 : ℝ)) ∧
      (∀ i x, (∀ k, 0 ≤ x k ∧ x k ≤ 2*Real.pi) → ∀ j,
        ‖fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1)‖ ≤ (m2 : ℝ)))
    (N b : ℕ) (hN : 0<N) (hprec : (2^b : ℝ)⁻¹ ≤ 1/64) :
    ∃ result, sourceMeanUnitExecution source m1 m2 N b=some result ∧ ∀ j,
      |(result j : ℝ)+(∫ u in Set.Icc (0 : Fin 3 → ℝ) 1,
        u (j+1)*sourceCurvature (fun x => v ((2*Real.pi) • x)) (WithLp.toLp 2 u) (j+1) j)| ≤
      3*((7*(m1 : ℝ))^2/2+(7*(m1 : ℝ))*(49*(m2 : ℝ)))/(N : ℝ)+
        2*(2^b : ℝ)⁻¹*(7*(m1 : ℝ)+1)^2 :=
  sourceMeanUnitExecution_error v hv hu source hs m1 m2 hm1 hm2 hb N b hN hprec

-- The automatic budgets are finite rational computations, including N=1.
example : sourceMeanMesh 0 0 (1/64)=1 ∧ sourceMeanSampleBits 0 (1/64)=9 ∧
    sourceMeanLengthBits 0 (1/64)=12 := by decide +kernel

example : sourceMeanMesh 1 1 (1/64)=282240 ∧ sourceMeanSampleBits 1 (1/64)=15 ∧
    sourceMeanLengthBits 1 (1/64)=18 := by decide +kernel

example : sourceMeanMesh (1/64) 0 (1/64)=5 ∧ sourceMeanSampleBits (1/64) (1/64)=10 ∧
    sourceMeanLengthBits (1/64) (1/64)=13 ∧
    sourceMeanSampleBits (1/64) (1/64)+2+rescaleSourceOverhead (1/64) 0=20 ∧
    4*(sourceMeanMesh (1/64) 0 (1/64))^3=500 := by decide +kernel

example : sourceMeanCompressedBound (1/65536)=1/256 ∧
    sourceMeanCompressedBound (1/64)=1/64 ∧ sourceMeanCompressedBound 0=0 := by decide +kernel

-- Positive, negative and zero-crossing numerator intervals; period
-- uncertainty remains even when the numerator error is exactly zero.
example : meanIntervalQuotient 2 1 6 1=⟨1/7,1/2⟩ := by decide +kernel
example : meanIntervalQuotient (-2) 1 6 1=⟨-1/2,-1/7⟩ := by decide +kernel
example : meanIntervalQuotient 0 1 6 1=⟨-1/6,1/6⟩ := by decide +kernel
example : meanIntervalQuotient 1 0 6 1=⟨1/7,1/6⟩ := by decide +kernel

example (source : RationalJetSource) (m2 tolerance : ℚ) :
    sourceMeanPhysicalExecution source 0 m2 tolerance=some (fun _ => ⟨0,0⟩) :=
  sourceMeanPhysicalExecution_zero source m2 tolerance

example (source : RationalJetSource) (m1 m2 tolerance : ℚ) :
    ∃ intervals, sourceMeanPhysicalExecution source m1 m2 tolerance=some intervals :=
  sourceMeanPhysicalExecution_success source m1 m2 tolerance

example (source : RationalJetSource) (m2 : ℚ) :
    sourceMeanSectorExecution source 0 m2=some
      ⟨fun _ => ⟨0,0⟩,fun _ => ⟨-1/2,0,1/2⟩⟩ := sourceMeanSectorExecution_zero source m2

example (source : RationalJetSource) (bounds : ℕ → ℚ) (hzero : bounds 1=0) (tolerance : ℚ) :
    sourceMeanBoundsPhysicalExecution source bounds tolerance=some (fun _ => ⟨0,0⟩) := by
  apply sourceMeanBoundsPhysicalExecution_zero
  rw [hzero]
  decide +kernel

-- The zero frame's second parameter is zero even if its unused raw bound
-- is nonzero. This avoids silently changing the source chart/seed target.
example (source : RationalJetSource) (bounds : ℕ → ℚ) :
    sourceMeanBoundsSectorExecution source bounds=
      sourceMeanSectorExecution source (sourceMeanCompressedBound (bounds 1))
        (if sourceMeanCompressedBound (bounds 1)=0 then 0 else sourceMeanCompressedBound (bounds 2)) :=
  sourceMeanBoundsSectorExecution_effective_eq source bounds

-- Actual raw-bound projection and the same source-built reference, with
-- ball support and physical separation. No lift or mean is supplied.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ x, ‖v x‖=1) (hp : IsPeriodicField v)
    (source : RationalJetSource) (hs : OriginalFirstJetAccurate v source)
    (bounds : ℕ → ℚ) (hb1 : 0 ≤ bounds 1) (hb2 : 0 ≤ bounds 2) (eta : ℚ) (he : 0<eta)
    (hb : (∀ x, (∀ k, 0 ≤ x k ∧ x k ≤ 2*Real.pi) → ∀ j,
        ‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ ≤ (bounds 1 : ℝ)) ∧
      (∀ i x, (∀ k, 0 ≤ x k ∧ x k ≤ 2*Real.pi) → ∀ j,
        ‖fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1)‖ ≤ (bounds 2 : ℝ)))
    (center : EuclideanSpace ℝ (Fin 3)) (radius mu : ℝ)
    (hball : ∀ x ∈ Metric.closedBall center radius, ∀ k, 0 ≤ x k ∧ x k ≤ 2*Real.pi)
    (hmu : 0<mu)
    (hgap : ∀ x ∈ Metric.closedBall center radius, ∀ a, OnCubeBoundary a → mu ≤ ‖x-a‖)
    (hoff : ∀ a b, InFundamentalCube a → InFundamentalCube b →
      a ∉ Metric.closedBall center radius → b ∉ Metric.closedBall center radius → v a=v b)
    (hmargin : 7*(eta : ℝ) ≤ mu/2) :
    let mean := fun j => physicalCubeMean (fun x => connection
      (sourcePeriodicReference v hv hu (originalFirstJetPair source 0)
        (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v source hs)
        (sourceMeanCompressedBound (bounds 1))
        (if sourceMeanCompressedBound (bounds 1)=0 then 0 else sourceMeanCompressedBound (bounds 2)) eta) x j)
    ∃ result, sourceMeanBoundsSectorExecution source bounds=some result ∧
      (∀ j, ((result.intervals j).lower : ℝ) ≤ mean j ∧ mean j ≤ ((result.intervals j).upper : ℝ) ∧
        ((result.intervals j).radius : ℝ) ≤ 1/64 ∧
        |mean j-((result.intervals j).midpoint : ℝ)| ≤ ((result.intervals j).radius : ℝ)) ∧
      (∀ j, (result.choices j).shift=0 ∨ (result.choices j).shift=-1/2) ∧
      (∀ j, (1/8 : ℚ)<(result.choices j).margin) ∧
      (∀ j, ((result.choices j).shift : ℝ)+1/8 < mean j+((result.choices j).winding : ℝ) ∧
        mean j+((result.choices j).winding : ℝ) < ((result.choices j).shift : ℝ)+7/8) ∧
      (∀ n : Fin 3 → ℤ,
        (∀ j, ((result.choices j).shift : ℝ)+1/8 < mean j+(n j : ℝ) ∧
          mean j+(n j : ℝ) < ((result.choices j).shift : ℝ)+7/8) →
        n=fun j => (result.choices j).winding) :=
  sourceMeanBoundsSectorExecution_correct v hv hu hp source hs bounds hb1 hb2 hb eta he
    (Metric.closedBall center radius) hball mu hmu hgap hoff hmargin

example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v) :
    spatialWordPartial v [2,0,2,1,0]=spatialWordPartial v [0,0,1,2,2] := by
  apply spatialWordPartial_perm v hv
  decide +kernel

-- Full original multi-index accuracy projects to the same finite first-jet
-- contract. Its target is the actual recursively differentiated source.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (source : RationalJetSource)
    (hs : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ 2*Real.pi) → ∀ j,
      |(source ((a,alpha),b) j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (WithLp.toLp 2 (fun i => (a i : ℝ))) j| ≤ (2^b : ℝ)⁻¹) :
    OriginalFirstJetAccurate v source := Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v source hs

example : sourceFrameBoundRun (fun r => (r : ℚ))=some
    (![1,1,2,3,4,5,6,7,8,9],[1,2,3,4,5,6,7,8,9]) := by decide +kernel

example : sourceFrameBoundRun (fun r => if r=1 then 0 else 1000000)=some
    ((fun r => if r=0 then 1 else 0),[1]) := by decide +kernel

example : sourceFrameBoundDecode 1 [2,3,4,5,6,7,8]=none := rfl
example : sourceFrameBoundDecode 1 [2,3,4,5,6,7,8,9,10]=none := rfl

-- The returned cache and trace come from one actual execution. All-order
-- physical multi-index bounds imply actual ordered and rescaled derivatives
-- through order nine, with no reference/lift derivative oracle.
example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ x, ‖v x‖=1) (hp : IsPeriodicField v) (bounds : ℕ → ℚ)
    (hb : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      (∀ i, 0 ≤ x i ∧ x i ≤ 2*Real.pi) →
      ‖spatialWordPartial v (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++
        List.replicate (alpha 2) 2) x‖ ≤ (bounds (∑ i : Fin 3, alpha i) : ℝ)) :
    ∃ packet labels, sourceFrameBoundRun bounds=some (packet,labels) ∧
      labels.length=(if sourceMeanCompressedBound (bounds 1)=0 then 1 else 9) ∧
      (∀ order ∈ labels, 1 ≤ order ∧ order ≤ 9) ∧
      (∀ (r : Fin 10) (w : List (Fin 3)), w.length=r.val → ∀ x,
        (∀ i, 0 ≤ x i ∧ x i ≤ 2*Real.pi) → ‖spatialWordPartial v w x‖ ≤ (packet r : ℝ)) ∧
      (∀ (r : Fin 10) (w : List (Fin 3)), w.length=r.val → ∀ u,
        (∀ i, 0 ≤ u i ∧ u i ≤ 1) →
        ‖spatialWordPartial (fun x => v ((2*Real.pi) • x)) w u‖ ≤
          ((7 : ℚ)^r.val*packet r : ℚ)) :=
  sourceFrameBoundRun_correct v hv hu hp bounds hb

example (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hv : ContDiff ℝ ∞ v)
    (hp : IsPeriodicField v)
    (hb : ∀ x, (∀ i, 0 ≤ x i ∧ x i ≤ 2*Real.pi) → ∀ i,
      ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ ≤ 0) :
    v=(fun _ => v 0) ∧ ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      spatialWordPartial v (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++
        List.replicate (alpha 2) 2) x=0 := by
  refine ⟨periodicSource_zero_first_constant v hv hp hb,?_⟩
  intro alpha ha x
  exact congrFun (periodicSource_zero_first_jet v hv hp hb alpha ha) x

-- This is a derivative-representation control, not a unit-spin example.
-- The third mixed derivative is 2, not a factorial-normalized Taylor coefficient.
private def mixedScalarPolynomial (x : SpatialPoint) : ℝ := x 0*x 0*x 1

private theorem mixedScalarPolynomial_dx : spatialWordPartial mixedScalarPolynomial [0]=
    fun x => 2*x 0*x 1 := by
  funext x
  have h0 : HasFDerivAt (fun y : SpatialPoint => y 0) (EuclideanSpace.proj 0 : SpatialPoint →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 0 : SpatialPoint →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun y : SpatialPoint => y 1) (EuclideanSpace.proj 1 : SpatialPoint →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 1 : SpatialPoint →L[ℝ] ℝ).hasFDerivAt
  have hd := (h0.mul h0).mul h1
  change HasFDerivAt mixedScalarPolynomial _ x at hd
  simp only [spatialWordPartial]
  rw [hd.fderiv]
  simp
  ring

example (x : SpatialPoint) : spatialWordPartial mixedScalarPolynomial [0,1,0] x=2 := by
  change fderiv ℝ (fun y => fderiv ℝ (spatialWordPartial mixedScalarPolynomial [0]) y
    (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 0 1)=2
  rw [mixedScalarPolynomial_dx]
  have hmid : (fun y : SpatialPoint => fderiv ℝ (fun z : SpatialPoint => 2*z 0*z 1) y
      (EuclideanSpace.single 1 1))=fun y => 2*y 0 := by
    funext y
    have h0 : HasFDerivAt (fun z : SpatialPoint => z 0) (EuclideanSpace.proj 0 : SpatialPoint →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj 0 : SpatialPoint →L[ℝ] ℝ).hasFDerivAt
    have h1 : HasFDerivAt (fun z : SpatialPoint => z 1) (EuclideanSpace.proj 1 : SpatialPoint →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj 1 : SpatialPoint →L[ℝ] ℝ).hasFDerivAt
    have hd := (h0.const_mul (2 : ℝ)).mul h1
    change HasFDerivAt (fun z : SpatialPoint => 2*z 0*z 1) _ y at hd
    rw [hd.fderiv]
    simp
  rw [hmid]
  have hd := ((EuclideanSpace.proj 0 : SpatialPoint →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul (2 : ℝ)
  change HasFDerivAt (fun y : SpatialPoint => 2*y 0) _ x at hd
  rw [hd.fderiv]
  simp

example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (u : SpatialPoint) :
    spatialWordPartial (fun x => v ((2*Real.pi) • x)) [0,1,2,0,1,2,0,1,2] u=
      (2*Real.pi)^9 • spatialWordPartial v [0,1,2,0,1,2,0,1,2] ((2*Real.pi) • u) :=
  congrFun (unitCoordinateSpin_word v hv [0,1,2,0,1,2,0,1,2]) u

-- Original full source/jet promises drive one bound cache and the mean
-- producer that consumes it. All returned certificates refer to that cache.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ x, ‖v x‖=1) (hp : IsPeriodicField v) (source : RationalJetSource)
    (hs : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ 2*Real.pi) → ∀ j,
      |(source ((a,alpha),b) j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (WithLp.toLp 2 (fun i => (a i : ℝ))) j| ≤ (2^b : ℝ)⁻¹)
    (bounds : ℕ → ℚ)
    (hb : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      (∀ i, 0 ≤ x i ∧ x i ≤ 2*Real.pi) →
      ‖spatialWordPartial v (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++
        List.replicate (alpha 2) 2) x‖ ≤ (bounds (∑ i : Fin 3, alpha i) : ℝ))
    (eta : ℚ) (he : 0<eta) (center : SpatialPoint) (radius mu : ℝ)
    (hball : ∀ x ∈ Metric.closedBall center radius, ∀ i, 0 ≤ x i ∧ x i ≤ 2*Real.pi)
    (hmu : 0<mu)
    (hgap : ∀ x ∈ Metric.closedBall center radius, ∀ a, OnCubeBoundary a → mu ≤ ‖x-a‖)
    (hoff : ∀ a b, InFundamentalCube a → InFundamentalCube b →
      a ∉ Metric.closedBall center radius → b ∉ Metric.closedBall center radius → v a=v b)
    (hmargin : 7*(eta : ℝ) ≤ mu/2) :
    ∃ result, cachedMeanPreparationRun source bounds=some result ∧
      result.boundRequests.length=(if sourceMeanCompressedBound (bounds 1)=0 then 1 else 9) ∧
      (∀ order ∈ result.boundRequests, 1 ≤ order ∧ order ≤ 9) ∧
      (∀ (r : Fin 10) (w : List (Fin 3)), w.length=r.val → ∀ x,
        (∀ i, 0 ≤ x i ∧ x i ≤ 2*Real.pi) →
        ‖spatialWordPartial v w x‖ ≤ (result.derivativeBounds r : ℝ)) ∧
      (∀ (r : Fin 10) (w : List (Fin 3)), w.length=r.val → ∀ u,
        (∀ i, 0 ≤ u i ∧ u i ≤ 1) →
        ‖spatialWordPartial (fun x => v ((2*Real.pi) • x)) w u‖ ≤
          ((7 : ℚ)^r.val*result.derivativeBounds r : ℚ)) ∧
      let mean := fun j => physicalCubeMean (fun x => connection
        (sourcePeriodicReference v hv hu (originalFirstJetPair source 0)
          (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v source (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v source hs))
          (result.derivativeBounds 1) (result.derivativeBounds 2) eta) x j)
      (∀ j, ((result.sector.intervals j).lower : ℝ) ≤ mean j ∧ mean j ≤ ((result.sector.intervals j).upper : ℝ) ∧
        ((result.sector.intervals j).radius : ℝ) ≤ 1/64 ∧
        |mean j-((result.sector.intervals j).midpoint : ℝ)| ≤ ((result.sector.intervals j).radius : ℝ)) ∧
      (∀ j, (result.sector.choices j).shift=0 ∨ (result.sector.choices j).shift=-1/2) ∧
      (∀ j, (1/8 : ℚ)<(result.sector.choices j).margin) ∧
      (∀ j, ((result.sector.choices j).shift : ℝ)+1/8 < mean j+((result.sector.choices j).winding : ℝ) ∧
        mean j+((result.sector.choices j).winding : ℝ) < ((result.sector.choices j).shift : ℝ)+7/8) ∧
      (∀ n : Fin 3 → ℤ,
        (∀ j, ((result.sector.choices j).shift : ℝ)+1/8 < mean j+(n j : ℝ) ∧
          mean j+(n j : ℝ) < ((result.sector.choices j).shift : ℝ)+7/8) →
        n=fun j => (result.sector.choices j).winding) :=
  cachedMeanPreparationRun_correct v hv hu hp source hs bounds hb eta he
    (Metric.closedBall center radius) hball mu hmu hgap hoff hmargin


-- The remainder really omits the unknown highest derivative.
example (F G : ℕ → ℝ) : wordProductRemainderMajorant F G 0=0 := by
  simp [wordProductRemainderMajorant,wordProductMajorant_zero]
example (F G : ℕ → ℝ) : wordProductRemainderMajorant F G 1=F 0*G 1 := by
  norm_num [wordProductRemainderMajorant_eq,Finset.sum_range_succ]
example (F G : ℕ → ℝ) :
    wordProductRemainderMajorant F G 2=F 0*G 2+2*F 1*G 1 := by
  norm_num [wordProductRemainderMajorant_eq,Finset.sum_range_succ]

example (F G : ℕ → ℝ) (n : ℕ) (a : ℝ) :
    wordProductRemainderMajorant (Function.update F n a) G n=
      wordProductRemainderMajorant F G n := by
  simp only [wordProductRemainderMajorant_eq]
  apply Finset.sum_congr rfl
  intro j hj
  have hne : j≠n := Nat.ne_of_lt (Finset.mem_range.mp hj)
  rw [Function.update_of_ne hne]

-- Nonzero skew coefficient and a forced solution of norm 2, not unit norm.
example : ‖(2 : ℝ) • phase 2‖ ≤ 2 := by
  have hq (t : ℝ) : HasDerivAt phase (phase t*iAxis) t := by
    convert phase_hasDerivAt t using 1
    ext <;> simp [phase,iAxis]
  have hz (t : ℝ) : HasDerivAt (fun t : ℝ => t • phase t)
      ((t • phase t)*iAxis+phase t) t := by
    refine ((hasDerivAt_id' t).smul (hq t)).congr_deriv ?_
    apply Quaternion.ext <;> simp
  have h := inhomogeneous_transport_norm_le (q := phase)
    (z := fun t : ℝ => t • phase t) (k := fun _ => iAxis) (f := phase)
    (a := 0) (b := 2) (E := 1) (by norm_num)
    (contDiff_phase.continuous.continuousOn)
    (fun t _ => (hq t).hasDerivWithinAt) (fun t _ => (hz t).hasDerivWithinAt)
    (fun _ _ => rfl) (fun t _ => phase_norm t) (by simp)
    (fun t _ => (phase_norm t).le)
  simpa using h

example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (u : SpatialPoint) :
    sourceHorizontalQuaternion (fun x => v (physicalPeriod • x)) u=
      physicalPeriod • sourceHorizontalQuaternion v (physicalPeriod • u) :=
  sourceHorizontalQuaternion_unit v hv u

example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (q₀ : ℍ) (h₀ : ‖q₀‖=1) (u : SpatialPoint) (hu0 : 0 ≤ u 0 ∧ u 0 ≤ 1) :
    fderiv ℝ (fun x => sourceLiftSpatialExtension v hv q₀ h₀ (physicalPeriod • x)) u
        (EuclideanSpace.single 0 1)=
      sourceLiftSpatialExtension v hv q₀ h₀ (physicalPeriod • u)*
        sourceHorizontalQuaternion (fun x => v (physicalPeriod • x)) u :=
  sourceLiftSpatialExtension_unit_timePartial v hv hu q₀ h₀ u hu0

example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (hp : IsPeriodicField v) (bounds : ℕ → ℚ)
    (hb : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x →
        ‖spatialWordPartial v
          (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ)) :
    ∃ packet labels, sourceFrameBoundRun bounds=some (packet,labels) ∧
      labels.length=(if sourceMeanCompressedBound (bounds 1)=0 then 1 else 9) ∧
      (∀ order ∈ labels, 1 ≤ order ∧ order ≤ 9) ∧
      (∀ (r : Fin 9) (w : List (Fin 3)), w.length=r.val → ∀ u, InUnitCube u →
        ‖spatialWordPartial (sourceHorizontalQuaternion (fun x => v (physicalPeriod • x))) w u‖ ≤
          (sourceFrameCoefficientMajorant packet r : ℝ)) :=
  sourceFrameBoundRun_coefficient_correct v hv hu hp bounds hb

example (packet : SourceFrameBoundPacket) :
    sourceFrameCoefficientMajorant packet 0=packet 0*(7*packet 1)/2 := by
  norm_num [sourceFrameCoefficientMajorant,sourceFrameUnitMajorant,sourceFrameUnitBound,
    Finset.sum_range_succ]
  ring

example (packet : SourceFrameBoundPacket) : sourceFrameCoefficientMajorant packet 8=
    (7 : ℚ)^9/2*(packet 0*packet 9+8*packet 1*packet 8+28*packet 2*packet 7+
      56*packet 3*packet 6+70*packet 4*packet 5+56*packet 5*packet 4+
      28*packet 6*packet 3+8*packet 7*packet 2+packet 8*packet 1) := by
  norm_num [sourceFrameCoefficientMajorant,sourceFrameUnitMajorant,sourceFrameUnitBound,
    Finset.sum_range_succ,Nat.choose]
  ring


-- Actual mixed transport derivatives, including both closed slab endpoints.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (q₀ : ℍ) (h₀ : ‖q₀‖=1) (w : List (Fin 3)) (x : SpatialPoint)
    (hx : 0 ≤ x 0 ∧ x 0 ≤ 1) :
    fderiv ℝ (spatialWordPartial
      (fun y => sourceLiftSpatialExtension v hv q₀ h₀ (physicalPeriod • y)) w) x
        (EuclideanSpace.single 0 1)=
      spatialWordPartial (fun y => sourceLiftSpatialExtension v hv q₀ h₀ (physicalPeriod • y)*
        sourceHorizontalQuaternion (fun z => v (physicalPeriod • z)) y) w x :=
  sourceLiftSpatialExtension_unit_word_ode v hv hu q₀ h₀ w x hx

example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (q₀ : ℍ) (h₀ : ‖q₀‖=1) :
    spatialWordPartial
      (fun y => sourceLiftSpatialExtension v hv q₀ h₀ (physicalPeriod • y)) [2,1,2]
      (WithLp.toLp 2 ![0,(1/2 : ℝ),(1/3 : ℝ)])=0 := by
  apply sourceLiftSpatialExtension_unit_transverse_initial v hv hu q₀ h₀
  · intro i hi
    fin_cases i <;> simp_all
  · simp
  · rfl

-- A longitudinal word does not inherit the pure-transverse zero initial data.
example : spatialWordPartial (fun x : SpatialPoint => phase (x 0)) [0] 0=iAxis := by
  have hd := (phase_hasDerivAt ((0 : SpatialPoint) 0)).hasFDerivAt.comp (0 : SpatialPoint)
    (EuclideanSpace.proj (0 : Fin 3) : SpatialPoint →L[ℝ] ℝ).hasFDerivAt
  change HasFDerivAt (fun x : SpatialPoint => phase (x 0)) _ (0 : SpatialPoint) at hd
  change fderiv ℝ (fun x : SpatialPoint => phase (x 0)) 0 (EuclideanSpace.single 0 1)=_
  rw [hd.fderiv]
  simp [phase]

-- The numerical recurrence is a genuine finite rational program.
example : transportWordMajorant (fun _ => 1) 0=1 := by decide +kernel
example : transportWordMajorant (fun _ => 1) 1=7 := by decide +kernel
example : transportWordMajorant (fun _ => 1) 2=105 := by decide +kernel
example : transportWordMajorant (fun _ => 1) 3=2359 := by decide +kernel
example : transportWordMajorant (fun _ => 0) 8=0 := by simp [transportWordMajorant]

-- Same returned original cache bounds every actual raw-lift word through
-- order eight, uniformly in any unit seed. No lift derivative is an input.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (hp : IsPeriodicField v) (bounds : ℕ → ℚ)
    (hb : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x →
        ‖spatialWordPartial v
          (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ)) :
    ∃ packet labels, sourceFrameBoundRun bounds=some (packet,labels) ∧
      labels.length=(if sourceMeanCompressedBound (bounds 1)=0 then 1 else 9) ∧
      (∀ order ∈ labels, 1 ≤ order ∧ order ≤ 9) ∧
      (∀ (q₀ : ℍ) (h₀ : ‖q₀‖=1) (r : Fin 9) (w : List (Fin 3)), w.length=r.val →
        ∀ u, InUnitCube u →
        ‖spatialWordPartial
          (fun y => sourceLiftSpatialExtension v hv q₀ h₀ (physicalPeriod • y)) w u‖ ≤
          (sourceFrameTransportMajorant packet r : ℝ)) :=
  sourceFrameBoundRun_transport_correct v hv hu hp bounds hb

example (K : ℕ → ℚ) : transportWordMajorant K 1=max (7*K 1) (K 0) := by
  norm_num [transportWordMajorant,Fin.sum_univ_succ]
example (K : ℕ → ℚ) : transportWordMajorant K 2=
    max (7*(2*K 1*transportWordMajorant K 1+K 2))
      (K 1+transportWordMajorant K 1*K 0) := by
  norm_num [transportWordMajorant,Fin.sum_univ_succ]

private theorem axisUnitForTransport : ‖iAxis‖=1 := by
  apply (normSq_eq_one_iff _).mp
  norm_num [iAxis,Quaternion.normSq_def']

-- Both induction branches, and two different unit seeds, share one packet.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (hp : IsPeriodicField v) (bounds : ℕ → ℚ) (hb : OriginalPositiveJetBounds v bounds) :
    ∃ packet labels, sourceFrameBoundRun bounds=some (packet,labels) ∧ ∀ u, InUnitCube u →
      (‖spatialWordPartial
        (fun y => sourceLiftSpatialExtension v hv 1 norm_one (physicalPeriod • y)) [0,2,1] u‖ ≤
          (sourceFrameTransportMajorant packet 3 : ℝ)) ∧
      (‖spatialWordPartial
        (fun y => sourceLiftSpatialExtension v hv iAxis axisUnitForTransport (physicalPeriod • y)) [1,2,1] u‖ ≤
          (sourceFrameTransportMajorant packet 3 : ℝ)) := by
  obtain ⟨packet,labels,hrun,hlen,hlabels,hQ⟩ :=
    sourceFrameBoundRun_transport_correct v hv hu hp bounds hb
  refine ⟨packet,labels,hrun,?_⟩
  intro u hucube
  constructor
  · exact hQ 1 norm_one 3 [0,2,1] rfl u hucube
  · exact hQ iAxis axisUnitForTransport 3 [1,2,1] rfl u hucube


-- Stored kappa/Q/Gamma values come from one zero-first-bound execution,
-- even though every unqueried higher raw bound is huge.
example : (cachedAngularPreparationRun (fun _ => ![123,456,789])
    (fun r => if r=1 then 0 else 1000000)).map
      (fun result => (result.transport.prepared.boundRequests,
        result.transport.coefficientBounds.toList,result.transport.transportBounds.toList,
        result.angularBounds.toList))=
    some ([1],[0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0]) := by
  decide +kernel

-- Restricting a face removes its normal derivatives; transverse words
-- retain the very same ordered derivative on the actual face.
example (f : SpatialPoint → ℍ) (hf : ContDiff ℝ ∞ f) (x : SpatialPoint) :
    spatialWordPartial (fun y => f (coordinateFace 0 1 y)) [2,0,1] x=0 := by
  rw [spatialWordPartial_coordinateFace f hf]
  simp
example (f : SpatialPoint → ℍ) (hf : ContDiff ℝ ∞ f) (x : SpatialPoint) :
    spatialWordPartial (fun y => f (coordinateFace 0 1 y)) [2,1,2] x=
      spatialWordPartial f [2,1,2] (coordinateFace 0 1 x) := by
  rw [spatialWordPartial_coordinateFace f hf]
  simp

-- Exact real scaling, not a congruence modulo a full turn.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ x, ‖v x‖=1) (q₀ : ℍ) (h₀ : ‖q₀‖=1) (x : SpatialPoint) :
    wordAngularRate (sourceUnitTerminalRatio v hv q₀ h₀) 1 x=
      physicalPeriod*circleAngularRate (terminalRatio v hv q₀ h₀)
        (physicalPeriod • spatialTransverseProjection x) :=
  sourceUnitTerminalRatio_angular_eq v hv hu q₀ h₀ x
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v)
    (q₀ : ℍ) (h₀ : ‖q₀‖=1) (x : SpatialPoint) :
    terminalRealPhase v hv q₀ h₀ (physicalPeriod • spatialTransverseProjection x)=
      circleLogPrimitive (fun p => terminalRatio v hv q₀ h₀ (physicalPeriod • p))
        (spatialTransverseProjection x) := sourceUnitRealPhase_primitive v hv q₀ h₀ x

-- The integral bridge differentiates the actual function for any word,
-- with explicit completeness and no assumed integral-error field.
example (g : SpatialPoint × ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (w : List (Fin 3)) (x : SpatialPoint) :
    spatialWordPartial (fun y => ∫ t in (0 : ℝ)..physicalPeriod, g (y,t)) w x=
      ∫ t in (0 : ℝ)..physicalPeriod, spatialWordPartial (fun y => g (y,t)) w x :=
  spatialWordPartial_intervalIntegral g hg w x

-- One literal original-input consumer returns one mean result and both
-- stored regularity vectors. It does not assume an unknown lift's bounds.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (hp : IsPeriodicField v) (source : RationalJetSource)
    (hs : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ physicalPeriod) → ∀ j,
      |(source ((a,alpha),b) j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (rationalSpatialPoint a) j| ≤ (2^b : ℝ)⁻¹)
    (bounds : ℕ → ℚ)
    (hb : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x →
        ‖spatialWordPartial v
          (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ))
    (eta : ℚ) (he : 0<eta) (center : SpatialPoint) (radius mu : ℝ)
    (hB : ∀ x ∈ Metric.closedBall center radius, InFundamentalCube x) (hm : 0<mu)
    (hg : ∀ x ∈ Metric.closedBall center radius, ∀ a, OnCubeBoundary a → mu ≤ ‖x-a‖)
    (hoff : ∀ a b, InFundamentalCube a → InFundamentalCube b →
      a ∉ Metric.closedBall center radius → b ∉ Metric.closedBall center radius → v a=v b)
    (hmargin : 7*(eta : ℝ) ≤ mu/2) :
    ∃ result, cachedAngularPreparationRun source bounds=some result ∧
      cachedTransportPreparationRun source bounds=some result.transport ∧
      result.transport.prepared.boundRequests.length=(if sourceMeanCompressedBound (bounds 1)=0 then 1 else 9) ∧
      (∀ order ∈ result.transport.prepared.boundRequests, 1 ≤ order ∧ order ≤ 9) ∧
      SourceMeanSectorCertificate (fun j => physicalCubeMean (fun x => connection
        (sourcePeriodicReference v hv hu (originalFirstJetPair source 0)
          (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v source (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v source hs))
          (result.transport.prepared.derivativeBounds 1) (result.transport.prepared.derivativeBounds 2) eta) x j))
        result.transport.prepared.sector ∧
      (∀ (q₀ : ℍ) (h₀ : ‖q₀‖=1) (r : Fin 9) (w : List (Fin 3)), w.length=r.val →
        ∀ u, InUnitCube u →
          ‖spatialWordPartial (fun y => sourceLiftSpatialExtension v hv q₀ h₀ (physicalPeriod • y)) w u‖ ≤
            (result.transport.transportBounds[r.val] : ℝ)) ∧
      (∀ (q₀ : ℍ) (h₀ : ‖q₀‖=1) (r : Fin 8) (w : List (Fin 3)), w.length=r.val →
        ∀ u, InUnitCube u →
        ‖spatialWordPartial (fun y => (star (sourceUnitTerminalRatio v hv q₀ h₀ y)*
          fderiv ℝ (sourceUnitTerminalRatio v hv q₀ h₀) y (EuclideanSpace.single 1 1)).imI) w u‖ ≤
          (result.angularBounds[r.val] : ℝ)) :=
  cachedAngularPreparationRun_correct v hv hu hp source hs bounds hb eta he
    (Metric.closedBall center radius) hB mu hm hg hoff hmargin


example : (Vector.ofFn (storedLambdaMajorant (Vector.ofFn
    (fun r : Fin 8 => (r.val+1 : ℚ))))).toList=[7,15,23,31,39,47,55,63] := by
  decide +kernel

-- The physical length L cancels against the actual 1/L integrand factor.
example (x : SpatialPoint) : coordinatePrimitive (fun _ => 1) x=x 1 := by
  simp [coordinatePrimitive]
example (x : SpatialPoint) :
    (∫ _t in (0 : ℝ)..physicalPeriod, (x 1/physicalPeriod : ℝ))=x 1 := by
  simpa only [coordinatePrimitiveSource,mul_one] using
    (coordinatePrimitive_eq_physical_integral (fun _ => 1) x).symm.trans
      (by simp [coordinatePrimitive])

example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (q₀ : ℍ) (h₀ : ‖q₀‖=1) :
    (fun x => fderiv ℝ (sourceUnitRealPhase v hv q₀ h₀) x (EuclideanSpace.single 1 1))=
      wordAngularRate (sourceUnitTerminalRatio v hv q₀ h₀) 1 :=
  sourceUnitRealPhase_y_partial v hv hu q₀ h₀

-- Both pure-transverse and mixed words are actual derivatives of the same
-- real primitive; no regularity hypothesis for that phase is added.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (hp : IsPeriodicField v) (bounds : ℕ → ℚ)
    (hb : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x →
        ‖spatialWordPartial v
          (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ)) :
    ∃ packet labels, sourceFrameBoundRun bounds=some (packet,labels) ∧
      labels.length=(if sourceMeanCompressedBound (bounds 1)=0 then 1 else 9) ∧
      (∀ order ∈ labels, 1 ≤ order ∧ order ≤ 9) ∧
      (∀ (q₀ : ℍ) (h₀ : ‖q₀‖=1) (r : Fin 8) (w : List (Fin 3)), w.length=r.val →
        ∀ x, InUnitCube x →
        ‖spatialWordPartial (fun y => terminalRealPhase v hv q₀ h₀
          (physicalPeriod • spatialTransverseProjection y)) w x‖ ≤
          (sourceFrameLambdaMajorant packet r : ℝ)) :=
  sourceFrameBoundRun_phase_correct v hv hu hp bounds hb


-- The cutoff budget executes integer coefficient vectors; Polynomial is
-- only its proved semantic interpretation.
example : (cutoffCoefficientRow 3).toList=[0,0,0,0,6,-6,1] := by decide +kernel
example : cutoffBumpMajorant 0=1 := by decide +kernel
example : cutoffBumpMajorant 1=4 := by decide +kernel
example : cutoffBumpMajorant 2=310 := by decide +kernel
example : cutoffBumpMajorant 3=66942 := by decide +kernel
example (n : ℕ) (x : ℝ) : |iteratedDeriv n expNegInvGlue x| ≤ (cutoffBumpMajorant n : ℝ) :=
  iteratedDeriv_expNegInvGlue_abs_le n x

example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (hp : IsPeriodicField v) (source : RationalJetSource)
    (hs : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ physicalPeriod) → ∀ j,
      |(source ((a,alpha),b) j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (rationalSpatialPoint a) j| ≤ (2^b : ℝ)⁻¹)
    (bounds : ℕ → ℚ)
    (hb : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x →
        ‖spatialWordPartial v
          (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ))
    (eta : ℚ) (he : 0<eta) (center : SpatialPoint) (radius mu : ℝ)
    (hB : ∀ x ∈ Metric.closedBall center radius, InFundamentalCube x) (hm : 0<mu)
    (hg : ∀ x ∈ Metric.closedBall center radius, ∀ a, OnCubeBoundary a → mu ≤ ‖x-a‖)
    (hoff : ∀ a b, InFundamentalCube a → InFundamentalCube b →
      a ∉ Metric.closedBall center radius → b ∉ Metric.closedBall center radius → v a=v b)
    (hmargin : 7*(eta : ℝ) ≤ mu/2) :
    ∃ result, cachedPhasePreparationRun source bounds=some result ∧
      cachedAngularPreparationRun source bounds=some result.angular ∧
      result.angular.transport.prepared.boundRequests.length=(if sourceMeanCompressedBound (bounds 1)=0 then 1 else 9) ∧
      (∀ order ∈ result.angular.transport.prepared.boundRequests, 1 ≤ order ∧ order ≤ 9) ∧
      SourceMeanSectorCertificate (fun j => physicalCubeMean (fun x => connection
        (sourcePeriodicReference v hv hu (originalFirstJetPair source 0)
          (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v source (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v source hs))
          (result.angular.transport.prepared.derivativeBounds 1)
          (result.angular.transport.prepared.derivativeBounds 2) eta) x j))
        result.angular.transport.prepared.sector ∧
      (∀ (q₀ : ℍ) (h₀ : ‖q₀‖=1) (r : Fin 8) (w : List (Fin 3)), w.length=r.val →
        ∀ x, InUnitCube x → ‖spatialWordPartial (fun y => terminalRealPhase v hv q₀ h₀
          (physicalPeriod • spatialTransverseProjection y)) w x‖ ≤
          (result.phaseBounds[r.val] : ℝ)) :=
  cachedPhasePreparationRun_correct v hv hu hp source hs bounds hb eta he
    (Metric.closedBall center radius) hB mu hm hg hoff hmargin

-- Executed integer/rational cutoff budgets, including zero order, retain
-- the actual denominator reciprocal and affine factor (4/eta)^n.
example : cutoffReciprocalMajorant 0=8 := by decide +kernel
example : cutoffReciprocalMajorant 1=512 := by decide +kernel
example : cutoffReciprocalMajorant 2=105216 := by decide +kernel
example : cutoffTransitionMajorant 1=544 := by decide +kernel
example : cutoffUnitMajorant (1/8) 0=1 := by decide +kernel
example : cutoffUnitMajorant (1/8) 1=17408 := by decide +kernel
example : cutoffUnitMajorant (1/8) 2=114475008 := by decide +kernel
example (x : ℝ) : (1/8 : ℝ) ≤ expNegInvGlue x+expNegInvGlue (1-x) :=
  cutoffDenominator_lower x
example (n : ℕ) (x : ℝ) :
    |iteratedDeriv n (fun y : ℝ => (expNegInvGlue y+expNegInvGlue (1-y))⁻¹) x| ≤
      (cutoffReciprocalMajorant n : ℝ) := cutoffReciprocal_derivative_bound n x
example (n : ℕ) (x : ℝ) :
    |iteratedDeriv n Real.smoothTransition x| ≤ (cutoffTransitionMajorant n : ℝ) :=
  cutoffTransition_derivative_bound n x
example (eta : ℚ) (he : 0<eta) (w : List (Fin 3)) (x : SpatialPoint) :
    ‖spatialWordPartial (fun y : SpatialPoint =>
      Real.smoothTransition ((y 0-(1-(eta : ℝ)/2))/((eta : ℝ)/4))) w x‖ ≤
      (cutoffUnitMajorant eta w.length : ℝ) := unitCutoffField_word_bound eta he w x

-- A transverse cutoff word vanishes; the derivative claim is global.
example (eta : ℝ) : spatialWordPartial (unitCutoffField eta) [0,2,0]=fun _ => 0 := by
  change spatialWordPartial (fun x : SpatialPoint => unitGluingCutoff eta (x 0)) [0,2,0]=_
  rw [spatialWordPartial_coordinate _ (contDiff_unitGluingCutoff eta)]
  funext x
  simp

example : storedCorrectionMajorant
    (Vector.ofFn (fun r : Fin 8 => cutoffUnitMajorant (1/8) r.val))
    (Vector.ofFn (fun r : Fin 8 => (r.val+1 : ℚ))) 2=114544643 := by decide +kernel
example : (Vector.ofFn (fun r : Fin 5 => phaseWordMajorant (fun n => (n+1 : ℚ)) r.val)).toList=
    [1,2,7,30,152] := by decide +kernel
example : phaseWordMajorant (fun _ => 0) 7=0 := by decide +kernel
example (f : SpatialPoint → ℝ) (hf : ContDiff ℝ ∞ f) (Phi : ℕ → ℚ)
    (N : ℕ) (x : SpatialPoint)
    (hPhi : ∀ w : List (Fin 3), w.length ≤ N → ‖spatialWordPartial f w x‖ ≤ (Phi w.length : ℝ))
    (w : List (Fin 3)) (hw : w.length ≤ N) :
    ‖spatialWordPartial (fun y => phase (f y)) w x‖ ≤ (phaseWordMajorant Phi w.length : ℝ) :=
  spatialWordPartial_phase_norm_le f hf Phi N x hPhi w hw

example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v)
    (q₀ : ℍ) (h₀ : ‖q₀‖=1) (eta : ℝ) (he : 0<eta) (he1 : eta ≤ 1/2) :
    (fun x => phase (-(Real.smoothTransition ((x 0-(1-eta/2))/(eta/4))*
      terminalRealPhase v hv q₀ h₀ (physicalPeriod • spatialTransverseProjection x)))*
      sourceLiftSpatialExtension v hv q₀ h₀ (physicalPeriod • x))=
    fun x => correctedReference v hv q₀ h₀ (physicalPeriod*eta) (physicalPeriod • x) :=
  sourceCorrectedUnitLift_eq_physical v hv q₀ h₀ eta he he1

-- Full literal original source, same returned mean/sector and true R0,...,R7.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (hp : IsPeriodicField v) (source : RationalJetSource)
    (hs : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ physicalPeriod) → ∀ j,
      |(source ((a,alpha),b) j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (rationalSpatialPoint a) j| ≤ (2^b : ℝ)⁻¹)
    (bounds : ℕ → ℚ)
    (hb : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x →
        ‖spatialWordPartial v
          (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ))
    (eta : ℚ) (he : 0<eta) (center : SpatialPoint) (radius mu : ℝ)
    (hB : ∀ x ∈ Metric.closedBall center radius, InFundamentalCube x) (hm : 0<mu)
    (hg : ∀ x ∈ Metric.closedBall center radius, ∀ a, OnCubeBoundary a → mu ≤ ‖x-a‖)
    (hoff : ∀ a b, InFundamentalCube a → InFundamentalCube b →
      a ∉ Metric.closedBall center radius → b ∉ Metric.closedBall center radius → v a=v b)
    (hmargin : 7*(eta : ℝ) ≤ mu/2) :
    ∃ result, cachedCorrectedPreparationRun source bounds eta=some result ∧
      cachedCorrectionPreparationRun source bounds eta=some result.correction ∧
      SourceMeanSectorCertificate (fun j => physicalCubeMean (fun x => connection
        (sourcePeriodicReference v hv hu (originalFirstJetPair source 0)
          (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v source (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v source hs))
          (result.correction.phase.angular.transport.prepared.derivativeBounds 1)
          (result.correction.phase.angular.transport.prepared.derivativeBounds 2) eta) x j))
        result.correction.phase.angular.transport.prepared.sector ∧
      (∀ (q₀ : ℍ) (h₀ : ‖q₀‖=1) (r : Fin 8) (w : List (Fin 3)), w.length=r.val →
        ∀ x, InUnitCube x → ‖spatialWordPartial (fun y =>
          phase (-(Real.smoothTransition ((y 0-(1-(eta : ℝ)/2))/((eta : ℝ)/4))*
            terminalRealPhase v hv q₀ h₀ (physicalPeriod • spatialTransverseProjection y)))*
            sourceLiftSpatialExtension v hv q₀ h₀ (physicalPeriod • y)) w x‖ ≤
          (result.correctedBounds[r.val] : ℝ)) :=
  cachedCorrectedPreparationRun_correct v hv hu hp source hs bounds hb eta he
    (Metric.closedBall center radius) hB mu hm hg hoff hmargin

example : storedCorrectionMajorant
    (Vector.ofFn (fun r : Fin 8 => cutoffUnitMajorant (1/8) r.val))
    (Vector.ofFn (fun r : Fin 8 => (r.val+1 : ℚ))) 1=17410 := by decide +kernel
example : storedCorrectedMajorant
    (Vector.ofFn (fun r : Fin 8 => phaseWordMajorant (fun n => (n+1 : ℚ)) r.val))
    (Vector.ofFn (fun r : Fin 9 => (r.val+1 : ℚ))) 2=18 := by decide +kernel

-- A zero first bound derives all higher zero caches without querying them;
-- the same actual run stores Lambda, Phi, E and R through the last index.
example : (cachedCorrectedPreparationRun (fun _ => ![123,456,789])
    (fun r => if r=1 then 0 else 1000000) (1/8)).map
      (fun result => (result.correction.phase.angular.transport.prepared.boundRequests,
        result.correction.phase.phaseBounds.toList,result.correction.correctionBounds.toList,
        result.exponentialBounds.toList,result.correctedBounds.toList))=
    some ([1],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],
      [1,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0]) := by decide +kernel

-- The correction is on the left; this seed does not commute with phase.
private def noncommSeed : Quaternion ℝ := ⟨0,0,1,0⟩
private def expectedK : Quaternion ℝ := ⟨0,0,0,1⟩
example : phase (Real.pi/2)*noncommSeed=expectedK := by
  ext <;> norm_num [phase,iAxis,noncommSeed,expectedK]
example : noncommSeed*phase (Real.pi/2)=-expectedK := by
  ext <;> norm_num [phase,iAxis,noncommSeed,expectedK]

-- The numerical R bound also consumes the exact physical corrected formula.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (hp : IsPeriodicField v) (bounds : ℕ → ℚ)
    (hb : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x →
        ‖spatialWordPartial v
          (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ))
    (source : RationalJetSource) (prepared : CachedMeanPreparation)
    (hrun : cachedMeanPreparationRun source bounds=some prepared)
    (eta : ℚ) (he : 0<eta) (he1 : eta ≤ 1/2) (q₀ : ℍ) (h₀ : ‖q₀‖=1)
    (r : Fin 8) (w : List (Fin 3)) (hw : w.length=r.val) (x : SpatialPoint) (hx : InUnitCube x) :
    ‖spatialWordPartial (fun y => correctedReference v hv q₀ h₀
      (physicalPeriod*(eta : ℝ)) (physicalPeriod • y)) w x‖ ≤
      ((materializeCorrectedPreparation eta prepared).correctedBounds[r.val] : ℝ) :=
  materializeCorrectedPreparation_physical_bound v hv hu hp bounds hb source prepared hrun eta he he1 q₀ h₀ r w hw x hx

-- The extension uses equality on an open neighborhood before differentiating.
-- Its continuous limits cover every face, edge and corner.
example (f g : SpatialPoint → ℍ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : ∀ x, (∀ i, 0 ≤ x i ∧ x i ≤ 1) → f x=g x)
    (w : List (Fin 3)) (x : SpatialPoint) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    spatialWordPartial f w x=spatialWordPartial g w x :=
  spatialWordPartial_eq_on_closedUnitCube f g hf hg he w x hx

example (f : SpatialPoint → ℍ) (hf : ContDiff ℝ ∞ f) (hp : IsPeriodicField f)
    (w : List (Fin 3)) : IsPeriodicField (spatialWordPartial f w) :=
  periodicField_spatialWordPartial f hf hp w
example (f : SpatialPoint → ℍ) (hf : ContDiff ℝ ∞ f) (hp : IsPeriodicField f)
    (w : List (Fin 3)) (M : ℝ)
    (hb : ∀ u, (∀ i, 0 ≤ u i ∧ u i ≤ 1) →
      ‖spatialWordPartial (fun y => f (physicalPeriod • y)) w u‖ ≤ M)
    (x : SpatialPoint) : ‖spatialWordPartial (fun y => f (physicalPeriod • y)) w x‖ ≤ M :=
  normalizedPeriodicWordBound_global f hf hp w M hb x

-- The connection is the actual inner-product expression, with the exact
-- physical factor L. Neither flatness nor an assumed connection modulus occurs.
example (q : SpatialPoint → ℍ) (hq : ContDiff ℝ ∞ q)
    (L : ℝ) (x : SpatialPoint) (i : Fin 3) :
    inner ℝ (iAxis*q (L • x))
      (fderiv ℝ (fun y => q (L • y)) x (EuclideanSpace.single i 1))=
      L*inner ℝ (iAxis*q (L • x)) (fderiv ℝ q (L • x) (EuclideanSpace.single i 1)) :=
  connection_scale q hq L x i
example (q : SpatialPoint → ℍ) (hq : ContDiff ℝ ∞ q)
    (i : Fin 3) (F : ℕ → ℝ) (w : List (Fin 3)) (x : SpatialPoint)
    (hb : ∀ z : List (Fin 3), z.length ≤ w.length+1 → ‖spatialWordPartial q z x‖ ≤ F z.length) :
    ‖spatialWordPartial (fun y => inner ℝ (iAxis*q y)
      (fderiv ℝ q y (EuclideanSpace.single i 1))) w x‖ ≤
      ∑ j ∈ Finset.range (w.length+1), (w.length.choose j : ℝ)*F j*F (w.length-j+1) :=
  connection_word_bound q hq i F w x hb

example : (Vector.ofFn (storedConnectionMajorant
    (Vector.ofFn (fun r : Fin 8 => (r.val+1 : ℚ))))).toList=[2,7,22,64,176,464,1184] := by decide +kernel

example : (cachedReferencePreparationRun (fun _ => ![123,456,789])
    (fun r => if r=1 then 0 else 1000000) (1/8)).map
      (fun result => (result.prepared.boundRequests,result.corrected.correctedBounds.toList,
        result.connectionBounds.toList))=
    some ([1],[1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0]) := by decide +kernel

example : connection (fun x : SpatialPoint => phase (x 0)) 0 0=1 := by
  have h := connection_gauge_unit (q := fun _ => (1 : ℍ)) (theta := fun y : SpatialPoint => y 0)
    (x := 0) (differentiableAt_const (1 : ℍ)) (EuclideanSpace.proj (0 : Fin 3) : SpatialPoint →L[ℝ] ℝ).differentiableAt norm_one 0
  have hd := (EuclideanSpace.proj (0 : Fin 3) : SpatialPoint →L[ℝ] ℝ).hasFDerivAt (x := (0 : SpatialPoint))
  change HasFDerivAt (fun y : SpatialPoint => y 0) _ 0 at hd
  rw [hd.fderiv] at h
  simpa [connection,spatialPartial,connectionValue,iAxis] using h

example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (hp : IsPeriodicField v) (source : RationalJetSource)
    (hs : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ physicalPeriod) → ∀ j,
      |(source ((a,alpha),b) j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (rationalSpatialPoint a) j| ≤ (2^b : ℝ)⁻¹)
    (bounds : ℕ → ℚ)
    (hb : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x →
        ‖spatialWordPartial v
          (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ))
    (eta : ℚ) (he : 0<eta) (he1 : eta ≤ 1/2) (center : SpatialPoint) (radius mu : ℝ)
    (hB : ∀ x ∈ Metric.closedBall center radius, InFundamentalCube x) (hm : 0<mu)
    (hg : ∀ x ∈ Metric.closedBall center radius, ∀ a, OnCubeBoundary a → mu ≤ ‖x-a‖)
    (hoff : ∀ a b, InFundamentalCube a → InFundamentalCube b →
      a ∉ Metric.closedBall center radius → b ∉ Metric.closedBall center radius → v a=v b)
    (hmargin : 7*(eta : ℝ) ≤ mu/2) :
    ∃ result, cachedReferencePreparationRun source bounds eta=some result ∧
      cachedCorrectedPreparationRun source bounds eta=some result.corrected ∧
      SourceMeanSectorCertificate (fun j => physicalCubeMean (fun x => connection
        (preparedPeriodicReference v hv hu source hs result.prepared eta) x j)) result.prepared.sector ∧
      (∀ (r : Fin 8) (w : List (Fin 3)), w.length=r.val → ∀ x,
        ‖spatialWordPartial (fun y => preparedPeriodicReference v hv hu source hs result.prepared eta
          (physicalPeriod • y)) w x‖ ≤ (result.corrected.correctedBounds[r.val] : ℝ)) ∧
      (∀ (r : Fin 7) (w : List (Fin 3)), w.length=r.val → ∀ i x,
        ‖spatialWordPartial (fun y => physicalPeriod*inner ℝ
          (iAxis*preparedPeriodicReference v hv hu source hs result.prepared eta (physicalPeriod • y))
          (fderiv ℝ (preparedPeriodicReference v hv hu source hs result.prepared eta) (physicalPeriod • y)
            (EuclideanSpace.single i 1))) w x‖ ≤ (result.connectionBounds[r.val] : ℝ)) :=
  cachedReferencePreparationRun_correct v hv hu hp source hs bounds hb eta he he1
    (Metric.closedBall center radius) hB mu hm hg hoff hmargin

-- A mixed fourth-order word is identified at the upper corner itself.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (q₀ : ℍ) (h₀ : ‖q₀‖=1) (hp : IsPeriodicField (sourceQuaternion v))
    (eta : ℝ) (he : 0<eta) (sc : ℍ) (hc : HasConstantCollar (sourceQuaternion v) eta sc)
    (hi : hopf q₀=sc) :
    spatialWordPartial (fun y => periodicReference v hv q₀ h₀ eta (physicalPeriod • y)) [2,0,1,2]
      (WithLp.toLp 2 (fun _ => (1 : ℝ)))=
    spatialWordPartial (fun y => correctedReference v hv q₀ h₀ eta (physicalPeriod • y)) [2,0,1,2]
      (WithLp.toLp 2 (fun _ => (1 : ℝ))) :=
  periodicReference_word_eq_corrected v hv hu q₀ h₀ hp eta he sc hc hi [2,0,1,2] _
    (fun _ => ⟨zero_le_one,le_rfl⟩)

-- Only the original gap is needed; the fixed collar is computed before epsilon.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (hp : IsPeriodicField v) (source : RationalJetSource)
    (hs : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ physicalPeriod) → ∀ j,
      |(source ((a,alpha),b) j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (rationalSpatialPoint a) j| ≤ (2^b : ℝ)⁻¹)
    (bounds : ℕ → ℚ)
    (hb : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x →
        ‖spatialWordPartial v
          (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ))
    (gap : ℚ) (hgap : 0<gap) (center : SpatialPoint) (radius : ℝ)
    (hB : ∀ x ∈ Metric.closedBall center radius, InFundamentalCube x)
    (hg : ∀ x ∈ Metric.closedBall center radius, ∀ a, OnCubeBoundary a → (gap : ℝ) ≤ ‖x-a‖)
    (hoff : ∀ a b, InFundamentalCube a → InFundamentalCube b →
      a ∉ Metric.closedBall center radius → b ∉ Metric.closedBall center radius → v a=v b) :
    ∃ result, cachedReferencePreparationFromGap source bounds gap=some result ∧
      cachedReferencePreparationRun source bounds (referenceUnitCollar gap)=some result ∧
      SourceMeanSectorCertificate (fun j => physicalCubeMean (fun x => connection
        (preparedPeriodicReference v hv hu source hs result.prepared (referenceUnitCollar gap)) x j)) result.prepared.sector ∧
      (∀ (r : Fin 8) (w : List (Fin 3)), w.length=r.val → ∀ x,
        ‖spatialWordPartial (fun y => preparedPeriodicReference v hv hu source hs result.prepared
          (referenceUnitCollar gap) (physicalPeriod • y)) w x‖ ≤ (result.corrected.correctedBounds[r.val] : ℝ)) ∧
      (∀ (r : Fin 7) (w : List (Fin 3)), w.length=r.val → ∀ i x,
        ‖spatialWordPartial (fun y => physicalPeriod*connection
          (preparedPeriodicReference v hv hu source hs result.prepared (referenceUnitCollar gap))
          (physicalPeriod • y) i) w x‖ ≤ (result.connectionBounds[r.val] : ℝ)) :=
  cachedReferencePreparationFromGap_correct v hv hu hp source hs bounds hb gap hgap
    (Metric.closedBall center radius) hB hg hoff

open Finset

example : frequencyRadius ![-2,1,-5]=5 := by decide +kernel
example : #(Finset.box 0 : Finset SpatialFrequency)=1 := by decide +kernel
example : #(Finset.box 1 : Finset SpatialFrequency)=26 := by decide +kernel
example : #(Finset.box 2 : Finset SpatialFrequency)=98 := by decide +kernel
example : #(Finset.Icc (-3 : SpatialFrequency) 3)=343 := by decide +kernel

example (x : SpatialPoint) : ‖unitFourierMode ![-2,1,-5] x‖=1 := unitFourierMode_norm _ x
example (x : SpatialPoint) (n : SpatialFrequency) :
    unitFourierMode ![-2,1,-5] (x+unitIntegerShift n)=unitFourierMode ![-2,1,-5] x :=
  unitFourierMode_periodic _ x n

-- Negative frequencies retain the sign of every odd derivative.
example (x : SpatialPoint) : spatialWordPartial (unitFourierMode ![-2,1,0]) [0] x=
    (-2*(physicalPeriod : ℂ)*Complex.I)*unitFourierMode ![-2,1,0] x := by
  rw [unitFourierMode_first]
  norm_num only [Matrix.cons_val_zero,Int.cast_neg,Int.cast_ofNat]
  ring

example (l k : SpatialFrequency) :
    unitFourierCoefficient (unitFourierMode l) (contDiff_unitFourierMode l).continuous
      (unitFourierMode_periodic l) k=if k=l then 1 else 0 := unitFourierCoefficient_mode l k

example : unitFourierCoefficient (fun _ : SpatialPoint => (1 : ℂ)) continuous_const
    (fun _ _ => rfl) 0=1 := by
  simpa only [unitFourierMode_zero,ite_true] using unitFourierCoefficient_mode 0 0

example (k : SpatialFrequency) (hk : k≠0) :
    unitFourierCoefficient (fun _ : SpatialPoint => (1 : ℂ)) continuous_const (fun _ _ => rfl) k=0 := by
  simpa only [unitFourierMode_zero,hk,ite_false] using unitFourierCoefficient_mode 0 k

example (f : SpatialPoint → ℂ) (hf : ContDiff ℝ ∞ f) (hp : IsUnitPeriodicField f)
    (k : SpatialFrequency) : unitFourierCoefficient f hf.continuous hp k=
      unitComplexCubeIntegral (fun x => unitFourierMode (-k) x*f x) :=
  unitFourierCoefficient_eq_cubeIntegral f hf.continuous hp k

-- A zero sixth-derivative bound does not remove the arbitrary DC value.
example (c : ℂ) (x : SpatialPoint) : HasSum
    (fun k : SpatialFrequency => unitFourierMode k x*
      unitFourierCoefficient (fun _ : SpatialPoint => c) continuous_const (fun _ _ => rfl) k) c := by
  apply unitFourier_hasSum (fun _ => c) contDiff_const (fun _ _ => rfl) 0 _ x
  intro i y _
  simp [spatialWordPartial_const]

example (f : SpatialPoint → ℂ) (hf : ContDiff ℝ ∞ f) (hp : IsUnitPeriodicField f) :
    unitFourierCoefficient (spatialWordPartial f (List.replicate 3 0))
      (contDiff_spatialWordPartial f hf (List.replicate 3 0)).continuous
      (unitPeriodicField_spatialWordPartial f hf hp (List.replicate 3 0)) ![-2,0,0]=
      (8*(physicalPeriod : ℂ)^3*Complex.I)*
        unitFourierCoefficient f hf.continuous hp ![-2,0,0] := by
  rw [unitFourierCoefficient_pure_word f hf hp ![-2,0,0] 0 3]
  have hI : Complex.I^3= -Complex.I := by rw [pow_succ,Complex.I_sq]; ring
  norm_num only [Matrix.cons_val_zero,Int.cast_neg,Int.cast_ofNat]
  simp only [mul_pow,hI]
  ring

example (f : SpatialPoint → ℂ) (hf : ContDiff ℝ ∞ f) (hp : IsUnitPeriodicField f)
    (M : ℝ) (hb : ∀ i x, InUnitCube x → ‖spatialWordPartial f (List.replicate 6 i) x‖ ≤ M)
    (x : SpatialPoint) : HasSum
      (fun k : SpatialFrequency => unitFourierMode k x*unitFourierCoefficient f hf.continuous hp k) (f x) :=
  unitFourier_hasSum f hf hp M hb x

-- The literal original source, gap and same returned mean/sector now
-- consume actual Fourier decay, absolute summability and reconstruction.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (hp : IsPeriodicField v) (source : RationalJetSource)
    (hs : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ physicalPeriod) → ∀ j,
      |(source ((a,alpha),b) j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (rationalSpatialPoint a) j| ≤ (2^b : ℝ)⁻¹)
    (bounds : ℕ → ℚ)
    (hb : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x →
        ‖spatialWordPartial v
          (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ))
    (gap : ℚ) (hgap : 0<gap) (center : SpatialPoint) (radius : ℝ)
    (hB : ∀ x ∈ Metric.closedBall center radius, InFundamentalCube x)
    (hg : ∀ x ∈ Metric.closedBall center radius, ∀ a, OnCubeBoundary a → (gap : ℝ) ≤ ‖x-a‖)
    (hoff : ∀ a b, InFundamentalCube a → InFundamentalCube b →
      a ∉ Metric.closedBall center radius → b ∉ Metric.closedBall center radius → v a=v b) :
    ∃ prepared, cachedMeanPreparationRun source bounds=some prepared ∧
      let eta := referenceUnitCollar gap
      let q := preparedPeriodicReference v hv hu source hs prepared eta
      let collar := referenceUnitCollar_spec gap hgap
      let margin : 7*(eta : ℝ) ≤ (gap : ℝ)/2 := by
        have h : ((7*eta : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
        simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
      let spec := sourcePeriodicReference_spec v hv hu hp (originalFirstJetPair source 0)
        (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v source (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v source hs))
        (prepared.derivativeBounds 1) (prepared.derivativeBounds 2) eta collar.1
        (Metric.closedBall center radius) hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
      SourceMeanSectorCertificate (fun j => physicalCubeMean (fun x => connection q x j)) prepared.sector ∧
      (∀ (j : Fin 3) (k : SpatialFrequency) (i : Fin 3), k i≠0 →
        ‖normalizedConnectionFourierCoefficient q spec.2.1.1 spec.1 j k‖ ≤
          ((materializeReferencePreparation eta prepared).connectionBounds[6] : ℝ)/
            (physicalPeriod^(6 : ℕ)*|(k i : ℝ)|^(6 : ℕ))) ∧
      (∀ j : Fin 3, Summable (normalizedConnectionFourierCoefficient q spec.2.1.1 spec.1 j) ∧
        ∀ x, HasSum (fun k : SpatialFrequency => unitFourierMode k x*
          normalizedConnectionFourierCoefficient q spec.2.1.1 spec.1 j k)
          (((physicalPeriod*inner ℝ (iAxis*q (physicalPeriod • x))
            (fderiv ℝ q (physicalPeriod • x) (EuclideanSpace.single j 1))) : ℝ) : ℂ)) := by
  let eta := referenceUnitCollar gap
  have collar := referenceUnitCollar_spec gap hgap
  have he1 : eta ≤ 1/2 := collar.2.1.trans (by norm_num)
  have margin : 7*(eta : ℝ) ≤ (gap : ℝ)/2 := by
    have h : ((7*eta : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
    simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
  obtain ⟨prepared,hrun,_,_,_,_,hsector⟩ := cachedMeanPreparationRun_correct v hv hu hp source hs bounds hb
    eta collar.1 (Metric.closedBall center radius) hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
  refine ⟨prepared,hrun,hsector,?_,?_⟩
  · exact materializeReferencePreparation_fourier_decay v hv hu hp source hs bounds hb prepared hrun
      eta collar.1 he1 (Metric.closedBall center radius) hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
  · exact materializeReferencePreparation_fourier_reconstruction v hv hu hp source hs bounds hb prepared hrun
      eta collar.1 he1 (Metric.closedBall center radius) hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin

example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (hp : IsPeriodicField v) (source : RationalJetSource)
    (hs : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ physicalPeriod) → ∀ j,
      |(source ((a,alpha),b) j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (rationalSpatialPoint a) j| ≤ (2^b : ℝ)⁻¹)
    (bounds : ℕ → ℚ)
    (hb : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x →
        ‖spatialWordPartial v
          (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ))
    (gap : ℚ) (hgap : 0<gap) (center : SpatialPoint) (radius : ℝ)
    (hB : ∀ x ∈ Metric.closedBall center radius, InFundamentalCube x)
    (hg : ∀ x ∈ Metric.closedBall center radius, ∀ a, OnCubeBoundary a → (gap : ℝ) ≤ ‖x-a‖)
    (hoff : ∀ a b, InFundamentalCube a → InFundamentalCube b →
      a ∉ Metric.closedBall center radius → b ∉ Metric.closedBall center radius → v a=v b) :
    ∃ prepared, cachedMeanPreparationRun source bounds=some prepared ∧
      let eta := referenceUnitCollar gap
      let q := preparedPeriodicReference v hv hu source hs prepared eta
      let collar := referenceUnitCollar_spec gap hgap
      let margin : 7*(eta : ℝ) ≤ (gap : ℝ)/2 := by
        have h : ((7*eta : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
        simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
      let spec := sourcePeriodicReference_spec v hv hu hp (originalFirstJetPair source 0)
        (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v source (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v source hs))
        (prepared.derivativeBounds 1) (prepared.derivativeBounds 2) eta collar.1
        (Metric.closedBall center radius) hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
      let chi := normalizedConnectionPoisson q spec.2.1.1 spec.1
      SourceMeanSectorCertificate (fun j => physicalCubeMean (fun x => connection q x j)) prepared.sector ∧
      ContDiff ℝ ∞ chi ∧ IsUnitPeriodicField chi ∧
      (∀ x, (∑ j : Fin 3, spatialWordPartial chi [j,j] x)=
        -∑ j : Fin 3, spatialWordPartial
          (fun u => physicalPeriod*inner ℝ (iAxis*q (physicalPeriod • u))
            (fderiv ℝ q (physicalPeriod • u) (EuclideanSpace.single j 1))) [j] x) ∧
      (∀ k : SpatialFrequency, k≠0 →
        ‖unitPoissonCoefficient (normalizedConnectionFourierCoefficient q spec.2.1.1 spec.1) k‖ ≤
          3*((materializeReferencePreparation eta prepared).connectionBounds[6] : ℝ)/
            (physicalPeriod^7*(frequencyRadius k : ℝ)^7)) ∧
      (∀ (w : List (Fin 3)), w.length≤2 → ∀ x,
        ‖spatialWordPartial chi w x‖ ≤
          156*((materializeReferencePreparation eta prepared).connectionBounds[6] : ℝ)) ∧
      (∫ u : Fin 3 → ℝ in Set.Icc 0 1, chi (WithLp.toLp 2 u))=0 ∧
      (∀ N : ℕ, 0<N → ∀ x,
        ‖chi x-Complex.reCLM (unitFourierTruncation (unitPoissonCoefficient
          (normalizedConnectionFourierCoefficient q spec.2.1.1 spec.1)) N x)‖ ≤
          156*((materializeReferencePreparation eta prepared).connectionBounds[6] : ℝ)/(N : ℝ)^3) := by
  let eta := referenceUnitCollar gap
  have collar := referenceUnitCollar_spec gap hgap
  have he1 : eta ≤ 1/2 := collar.2.1.trans (by norm_num)
  have margin : 7*(eta : ℝ) ≤ (gap : ℝ)/2 := by
    have h : ((7*eta : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
    simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
  obtain ⟨prepared,hrun,_,_,_,_,hsector⟩ := cachedMeanPreparationRun_correct v hv hu hp source hs bounds hb
    eta collar.1 (Metric.closedBall center radius) hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
  let q := preparedPeriodicReference v hv hu source hs prepared eta
  have spec := sourcePeriodicReference_spec v hv hu hp (originalFirstJetPair source 0)
    (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v source (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v source hs))
    (prepared.derivativeBounds 1) (prepared.derivativeBounds 2) eta collar.1
    (Metric.closedBall center radius) hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
  have hchi := normalizedConnectionPoisson_spec q spec.2.1.1 spec.1
  have hC6 : ∀ j i x, InUnitCube x →
      ‖spatialWordPartial (normalizedConnectionReal q j) (List.replicate 6 i) x‖ ≤
        ((materializeReferencePreparation eta prepared).connectionBounds[6] : ℝ) := by
    intro j i x _
    exact materializeReferencePreparation_connection_bound v hv hu hp source hs bounds hb prepared hrun
      eta collar.1 he1 (Metric.closedBall center radius) hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
      6 (List.replicate 6 i) (by simp) j x
  refine ⟨prepared,hrun,hsector,hchi.1,hchi.2.1,hchi.2.2,?_,?_,?_,?_⟩
  · intro k hk
    exact normalizedConnectionPoisson_c6_decay q spec.2.1.1 spec.1 _ hC6 k hk
  · intro w hw x
    exact normalizedConnectionPoisson_word_bound q spec.2.1.1 spec.1 _ hC6 w hw x
  · exact normalizedConnectionPoisson_mean_zero q spec.2.1.1 spec.1
  · intro N hN x
    exact normalizedConnectionPoisson_truncation_bound q spec.2.1.1 spec.1 _ hC6 N hN x

example (a : Fin 3 → SpatialFrequency → ℂ) : unitPoissonCoefficient a 0=0 :=
  unitPoissonCoefficient_zero a

example (x : SpatialPoint) :
    ‖iteratedFDeriv ℝ 4 (unitFourierMode ![-2,1,0]) x‖ ≤
      ‖fourierModeExponent ![-2,1,0]‖^4 := unitFourierMode_iteratedFDeriv_norm_le _ 4 x

-- Arbitrary DC values remain in C, while their Poisson phase is exactly zero.
example (c : Fin 3 → ℂ) (x : SpatialPoint) :
    unitRealPoisson (fun j _ => c j) (fun _ => contDiff_const) (fun _ _ _ => rfl) x=0 := by
  have hb : ∀ j i y, InUnitCube y →
      ‖spatialWordPartial (fun _ : SpatialPoint => c j) (List.replicate 6 i) y‖ ≤ (0 : ℝ) := by
    intro j i y _
    simp [spatialWordPartial_const]
  have h := unitRealPoisson_word_bound (fun j _ => c j) (fun _ => contDiff_const)
    (fun _ _ _ => rfl) 0 hb [] (by simp) x
  exact norm_le_zero_iff.mp (by simpa only [spatialWordPartial,mul_zero] using h)

-- A negative nonzero coordinate retains both the odd sign and the L divisor.
example : unitPoissonCoefficient (fun j _ => if j=0 then (1 : ℂ) else 0) ![-2,0,0]=
    -Complex.I/(2*(physicalPeriod : ℂ)) := by
  have hL : (physicalPeriod : ℂ)≠0 := by exact_mod_cast physicalPeriod_pos.ne'
  simp only [unitPoissonCoefficient,frequencyEnergy,Fin.sum_univ_three,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  norm_num
  field_simp [hL]
  norm_num

example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (hp : IsPeriodicField v) (source : RationalJetSource)
    (hs : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ physicalPeriod) → ∀ j,
      |(source ((a,alpha),b) j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (rationalSpatialPoint a) j| ≤ (2^b : ℝ)⁻¹)
    (bounds : ℕ → ℚ)
    (hb : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x →
        ‖spatialWordPartial v
          (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ))
    (gap : ℚ) (hgap : 0<gap) (center : SpatialPoint) (radius : ℝ)
    (hB : ∀ x ∈ Metric.closedBall center radius, InFundamentalCube x)
    (hg : ∀ x ∈ Metric.closedBall center radius, ∀ a, OnCubeBoundary a → (gap : ℝ) ≤ ‖x-a‖)
    (hoff : ∀ a b, InFundamentalCube a → InFundamentalCube b →
      a ∉ Metric.closedBall center radius → b ∉ Metric.closedBall center radius → v a=v b) :
    ∃ prepared, cachedMeanPreparationRun source bounds=some prepared ∧
      let eta := referenceUnitCollar gap
      let q := preparedPeriodicReference v hv hu source hs prepared eta
      let collar := referenceUnitCollar_spec gap hgap
      let margin : 7*(eta : ℝ) ≤ (gap : ℝ)/2 := by
        have h : ((7*eta : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
        simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
      let spec := sourcePeriodicReference_spec v hv hu hp (originalFirstJetPair source 0)
        (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v source (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v source hs))
        (prepared.derivativeBounds 1) (prepared.derivativeBounds 2) eta collar.1
        (Metric.closedBall center radius) hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
      let R := poissonCorrectedLift q spec.2.1.1 spec.1
      SourceMeanSectorCertificate (fun j => physicalCubeMean (fun x => connection q x j)) prepared.sector ∧
      IsSmoothUnitLift (sourceQuaternion v) R ∧ IsPeriodicField R ∧ IsSolenoidal R ∧
      R 0=rescaledOriginSeed v (originalFirstJetPair source 0) (prepared.derivativeBounds 1) (prepared.derivativeBounds 2) ∧
      (∀ j x, connection R x j=connection q x j+physicalPeriod⁻¹*
        spatialWordPartial (normalizedConnectionPoisson q spec.2.1.1 spec.1) [j] (physicalPeriod⁻¹ • x)) ∧
      (∀ j, physicalCubeMean (fun x => connection R x j)=physicalCubeMean (fun x => connection q x j)) := by
  let eta := referenceUnitCollar gap
  have collar := referenceUnitCollar_spec gap hgap
  have margin : 7*(eta : ℝ) ≤ (gap : ℝ)/2 := by
    have h : ((7*eta : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
    simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
  obtain ⟨prepared,hrun,_,_,_,_,hsector⟩ := cachedMeanPreparationRun_correct v hv hu hp source hs bounds hb
    eta collar.1 (Metric.closedBall center radius) hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
  let q := preparedPeriodicReference v hv hu source hs prepared eta
  have spec := sourcePeriodicReference_spec v hv hu hp (originalFirstJetPair source 0)
    (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v source (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v source hs))
    (prepared.derivativeBounds 1) (prepared.derivativeBounds 2) eta collar.1
    (Metric.closedBall center radius) hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
  have hqunit : ∀ x, ‖q x‖=1 := fun x => (spec.2.1.2 x).1
  refine ⟨prepared,hrun,hsector,?_,poissonCorrectedLift_periodic q spec.2.1.1 spec.1,
    poissonCorrectedLift_solenoidal q spec.2.1.1 spec.1 hqunit,?_,?_,?_⟩
  · refine ⟨poissonCorrectedLift_contDiff q spec.2.1.1 spec.1,?_⟩
    intro x
    exact ⟨poissonCorrectedLift_norm q spec.2.1.1 spec.1 hqunit x,
      (poissonCorrectedLift_hopf q spec.2.1.1 spec.1 x).trans (spec.2.1.2 x).2⟩
  · exact (poissonCorrectedLift_origin q spec.2.1.1 spec.1).trans spec.2.2
  · exact poissonCorrectedLift_connection q spec.2.1.1 spec.1 hqunit
  · exact poissonCorrectedLift_mean q spec.2.1.1 spec.1 hqunit

open Finset MeasureTheory

example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (hp : IsPeriodicField v) (source : RationalJetSource)
    (hs : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ physicalPeriod) → ∀ j,
      |(source ((a,alpha),b) j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (rationalSpatialPoint a) j| ≤ (2^b : ℝ)⁻¹)
    (bounds : ℕ → ℚ)
    (hb : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x →
        ‖spatialWordPartial v
          (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ))
    (gap : ℚ) (hgap : 0<gap) (center : SpatialPoint) (radius : ℝ)
    (hB : ∀ x ∈ Metric.closedBall center radius, InFundamentalCube x)
    (hg : ∀ x ∈ Metric.closedBall center radius, ∀ a, OnCubeBoundary a → (gap : ℝ) ≤ ‖x-a‖)
    (hoff : ∀ a b, InFundamentalCube a → InFundamentalCube b →
      a ∉ Metric.closedBall center radius → b ∉ Metric.closedBall center radius → v a=v b) :
    ∃ prepared, cachedMeanPreparationRun source bounds=some prepared ∧
      let eta := referenceUnitCollar gap
      let q := preparedPeriodicReference v hv hu source hs prepared eta
      let collar := referenceUnitCollar_spec gap hgap
      let margin : 7*(eta : ℝ) ≤ (gap : ℝ)/2 := by
        have h : ((7*eta : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
        simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
      let spec := sourcePeriodicReference_spec v hv hu hp (originalFirstJetPair source 0)
        (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v source (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v source hs))
        (prepared.derivativeBounds 1) (prepared.derivativeBounds 2) eta collar.1
        (Metric.closedBall center radius) hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
      let Q := selectedPoissonGauge q spec.2.1.1 spec.1 prepared.sector
      IsSmoothUnitLift (sourceQuaternion v) Q ∧ IsPeriodicField Q ∧ IsSolenoidal Q ∧
      Q 0=rescaledOriginSeed v (originalFirstJetPair source 0) (prepared.derivativeBounds 1) (prepared.derivativeBounds 2) ∧
      (∀ j, physicalCubeMean (fun x => connection Q x j)=
        physicalCubeMean (fun x => connection q x j)+((prepared.sector.choices j).winding : ℝ)) ∧
      (∀ j, ((prepared.sector.choices j).shift : ℝ)+1/8 < physicalCubeMean (fun x => connection Q x j) ∧
        physicalCubeMean (fun x => connection Q x j)<((prepared.sector.choices j).shift : ℝ)+7/8) ∧
      (∀ j, (prepared.sector.choices j).shift=0 ∨ (prepared.sector.choices j).shift=-1/2) ∧
      (∀ j, (1/8 : ℚ)<(prepared.sector.choices j).margin) ∧
      (∀ j, (∫ t in (0 : ℝ)..physicalPeriod,
        connection Q (t • EuclideanSpace.single j 1) j)=physicalPeriod*((prepared.sector.choices j).winding : ℝ)) ∧
      (∀ j, phase (∫ t in (0 : ℝ)..physicalPeriod,
        connection Q (t • EuclideanSpace.single j 1) j)=1) ∧
      (∀ hbar j, (∫ t in (0 : ℝ)..physicalPeriod,
        velocity hbar Q (t • EuclideanSpace.single j 1) j)=hbar*physicalPeriod*((prepared.sector.choices j).winding : ℝ)) ∧
      (∀ n : Fin 3 → ℤ,
        (∀ j, ((prepared.sector.choices j).shift : ℝ)+1/8<physicalCubeMean (fun x => connection q x j)+(n j : ℝ) ∧
          physicalCubeMean (fun x => connection q x j)+(n j : ℝ)<((prepared.sector.choices j).shift : ℝ)+7/8) →
        n=fun j => (prepared.sector.choices j).winding) := by
  let eta := referenceUnitCollar gap
  have collar := referenceUnitCollar_spec gap hgap
  have margin : 7*(eta : ℝ) ≤ (gap : ℝ)/2 := by
    have h : ((7*eta : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
    simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
  obtain ⟨prepared,hrun,_,_,_,_,hsector⟩ := cachedMeanPreparationRun_correct v hv hu hp source hs bounds hb
    eta collar.1 (Metric.closedBall center radius) hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
  let q := preparedPeriodicReference v hv hu source hs prepared eta
  have spec := sourcePeriodicReference_spec v hv hu hp (originalFirstJetPair source 0)
    (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v source (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v source hs))
    (prepared.derivativeBounds 1) (prepared.derivativeBounds 2) eta collar.1
    (Metric.closedBall center radius) hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
  have hqunit : ∀ x, ‖q x‖=1 := fun x => (spec.2.1.2 x).1
  have hperiod (j : Fin 3) :
      (∫ t in (0 : ℝ)..physicalPeriod,
        connection (selectedPoissonGauge q spec.2.1.1 spec.1 prepared.sector)
          (t • EuclideanSpace.single j 1) j)=physicalPeriod*((prepared.sector.choices j).winding : ℝ) := by
    have h := selectedPoissonGauge_connection_period q spec.2.1.1 spec.1 hqunit prepared.sector j 0
    simp only [zero_add] at h
    have href : (∫ t in (0 : ℝ)..physicalPeriod,
        connection q (t • EuclideanSpace.single j 1) j)=0 :=
      sourcePeriodicReference_connection_period v hv hu hp (originalFirstJetPair source 0)
      (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v source (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v source hs))
      (prepared.derivativeBounds 1) (prepared.derivativeBounds 2) eta collar.1
      (Metric.closedBall center radius) hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin j
    rw [href,zero_add] at h
    exact h
  refine ⟨prepared,hrun,?_,selectedPoissonGauge_periodic q spec.2.1.1 spec.1 prepared.sector,
    selectedPoissonGauge_solenoidal q spec.2.1.1 spec.1 hqunit prepared.sector,?_,?_,?_,
    hsector.2.1,hsector.2.2.1,hperiod,?_,?_,?_⟩
  · refine ⟨selectedPoissonGauge_contDiff q spec.2.1.1 spec.1 prepared.sector,?_⟩
    intro x
    exact ⟨selectedPoissonGauge_norm q spec.2.1.1 spec.1 hqunit prepared.sector x,
      (selectedPoissonGauge_hopf q spec.2.1.1 spec.1 prepared.sector x).trans (spec.2.1.2 x).2⟩
  · exact (selectedPoissonGauge_origin q spec.2.1.1 spec.1 prepared.sector).trans spec.2.2
  · exact selectedPoissonGauge_mean q spec.2.1.1 spec.1 hqunit prepared.sector
  · exact selectedPoissonGauge_mean_cell q spec.2.1.1 spec.1 hqunit prepared.sector hsector
  · intro j
    rw [hperiod j,mul_comm physicalPeriod]
    simpa [phase] using phase_int_period (0 : ℝ) (prepared.sector.choices j).winding
  · intro hbar j
    change (∫ t in (0 : ℝ)..physicalPeriod,
      hbar*connection (selectedPoissonGauge q spec.2.1.1 spec.1 prepared.sector)
        (t • EuclideanSpace.single j 1) j)=_
    rw [intervalIntegral.integral_const_mul,hperiod]
    ring
  · exact selectedPoissonGauge_integer_unique q prepared.sector hsector

example (sigma : {s : Quaternion ℝ // s.re=0 ∧ ‖s‖=1} → Quaternion ℝ)
    (hcontinuous : Continuous sigma) (hunit : ∀ s, ‖sigma s‖=1)
    (hlift : ∀ s, star (sigma s)*iAxis*sigma s=s.val) : False :=
  no_continuous_global_hopf_section sigma hcontinuous hunit hlift

example (q r : Quaternion ℝ) (hq : ‖q‖=1) (hr : ‖r‖=1)
    (h : star r*iAxis*r=star q*iAxis*q) :
    (r*star q).imJ=0 ∧ (r*star q).imK=0 := sameHopf_ratio_components q r hq hr h

example (q : Quaternion ℝ) (hq : ‖q‖=1) (n : Fin 3 → ℤ) (x : SpatialPoint) :
    ‖integerGauge (fun _ => q) n x‖=1 ∧ hopf (integerGauge (fun _ => q) n x)=hopf q :=
  ⟨integerGauge_norm _ (fun _ => hq) _ _,integerGauge_hopf _ _ _⟩

example (q r : QuaternionField) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (huq : ∀ x, ‖q x‖=1) (hur : ∀ x, ‖r x‖=1)
    (hh : ∀ x, star (r x)*iAxis*r x=star (q x)*iAxis*q x)
    (x : SpatialPoint) (j : Fin 3) :
    fderiv ℝ (fun y => r y*star (q y)) x (EuclideanSpace.single j 1)=
      (connection r x j-connection q x j) • (iAxis*(r x*star (q x))) :=
  sameHopf_ratio_partial q r hq hr huq hur hh x j

open Finset MeasureTheory


example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1)
    (hp : IsPeriodicField v) (source : RationalJetSource)
    (hs : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ physicalPeriod) → ∀ j,
      |(source ((a,alpha),b) j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (rationalSpatialPoint a) j| ≤ (2^b : ℝ)⁻¹)
    (bounds : ℕ → ℚ)
    (hb : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x →
        ‖spatialWordPartial v
          (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ))
    (gap : ℚ) (hgap : 0<gap) (center : SpatialPoint) (radius : ℝ)
    (hB : ∀ x ∈ Metric.closedBall center radius, InFundamentalCube x)
    (hg : ∀ x ∈ Metric.closedBall center radius, ∀ a, OnCubeBoundary a → (gap : ℝ) ≤ ‖x-a‖)
    (hoff : ∀ a b, InFundamentalCube a → InFundamentalCube b →
      a ∉ Metric.closedBall center radius → b ∉ Metric.closedBall center radius → v a=v b) :
    ∃ prepared, cachedMeanPreparationRun source bounds=some prepared ∧
      let eta := referenceUnitCollar gap
      let q := preparedPeriodicReference v hv hu source hs prepared eta
      let collar := referenceUnitCollar_spec gap hgap
      let margin : 7*(eta : ℝ) ≤ (gap : ℝ)/2 := by
        have h : ((7*eta : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
        simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
      let spec := sourcePeriodicReference_spec v hv hu hp (originalFirstJetPair source 0)
        (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v source (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v source hs))
        (prepared.derivativeBounds 1) (prepared.derivativeBounds 2) eta collar.1
        (Metric.closedBall center radius) hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
      let Q := selectedPoissonGauge q spec.2.1.1 spec.1 prepared.sector
      let chart := chosenOriginChart (rescaledSpinSamples (originalFirstJetPair source 0)
        (prepared.derivativeBounds 1) (prepared.derivativeBounds 2))
      IsSmoothUnitLift (sourceQuaternion v) Q ∧ IsPeriodicField Q ∧ IsSolenoidal Q ∧
      Q 0=rescaledOriginSeed v (originalFirstJetPair source 0) (prepared.derivativeBounds 1) (prepared.derivativeBounds 2) ∧
      (∀ j, physicalCubeMean (fun x => connection Q x j)=
        physicalCubeMean (fun x => connection q x j)+((prepared.sector.choices j).winding : ℝ)) ∧
      (∀ j, ((prepared.sector.choices j).shift : ℝ)+1/8 < physicalCubeMean (fun x => connection Q x j) ∧
        physicalCubeMean (fun x => connection Q x j)<((prepared.sector.choices j).shift : ℝ)+7/8) ∧
      (∀ j, (prepared.sector.choices j).shift=0 ∨ (prepared.sector.choices j).shift=-1/2) ∧
      (∀ j, (1/8 : ℚ)<(prepared.sector.choices j).margin) ∧
      (∀ j, (∫ t in (0 : ℝ)..physicalPeriod,
        connection Q (t • EuclideanSpace.single j 1) j)=physicalPeriod*((prepared.sector.choices j).winding : ℝ)) ∧
      (∀ j, phase (∫ t in (0 : ℝ)..physicalPeriod,
        connection Q (t • EuclideanSpace.single j 1) j)=1) ∧
      (∀ hbar j, (∫ t in (0 : ℝ)..physicalPeriod,
        velocity hbar Q (t • EuclideanSpace.single j 1) j)=hbar*physicalPeriod*((prepared.sector.choices j).winding : ℝ)) ∧
      HasSeedChartPhase chart (Q 0) ∧
      (∀ r : QuaternionField, ContDiff ℝ ∞ r → (∀ x, ‖r x‖=1) → IsPeriodicField r → IsSolenoidal r →
        (∀ x, hopf (r x)=sourceQuaternion v x) → HasSeedChartPhase chart (r 0) →
        (∀ j, ((prepared.sector.choices j).shift : ℝ)+1/8<physicalCubeMean (fun x => connection r x j) ∧
          physicalCubeMean (fun x => connection r x j)<((prepared.sector.choices j).shift : ℝ)+7/8) → r=Q) ∧
      (∀ target : SeedChart,
        (match target with
          | .north => -(1/2 : ℝ)<(sourceQuaternion v 0).imI
          | .south => (sourceQuaternion v 0).imI<(1/2 : ℝ)) →
        let R := constantLeftGauge (seedChartTransition chart target (sourceQuaternion v 0)) Q
        IsSmoothUnitLift (sourceQuaternion v) R ∧ IsPeriodicField R ∧ IsSolenoidal R ∧
          (∀ x j, connection R x j=connection Q x j) ∧ HasSeedChartPhase target (R 0)) ∧
      (∀ n : Fin 3 → ℤ,
        (∀ j, ((prepared.sector.choices j).shift : ℝ)+1/8<physicalCubeMean (fun x => connection q x j)+(n j : ℝ) ∧
          physicalCubeMean (fun x => connection q x j)+(n j : ℝ)<((prepared.sector.choices j).shift : ℝ)+7/8) →
        n=fun j => (prepared.sector.choices j).winding) := by
  let eta := referenceUnitCollar gap
  have collar := referenceUnitCollar_spec gap hgap
  have margin : 7*(eta : ℝ) ≤ (gap : ℝ)/2 := by
    have h : ((7*eta : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
    simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
  obtain ⟨prepared,hrun,_,_,_,_,hsector⟩ := cachedMeanPreparationRun_correct v hv hu hp source hs bounds hb
    eta collar.1 (Metric.closedBall center radius) hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
  let q := preparedPeriodicReference v hv hu source hs prepared eta
  have spec := sourcePeriodicReference_spec v hv hu hp (originalFirstJetPair source 0)
    (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v source (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v source hs))
    (prepared.derivativeBounds 1) (prepared.derivativeBounds 2) eta collar.1
    (Metric.closedBall center radius) hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
  have hqunit : ∀ x, ‖q x‖=1 := fun x => (spec.2.1.2 x).1
  let chart := chosenOriginChart (rescaledSpinSamples (originalFirstJetPair source 0)
    (prepared.derivativeBounds 1) (prepared.derivativeBounds 2))
  have hqchart : HasSeedChartPhase chart (q 0) := by
    have h0 : q 0=rescaledOriginSeed v (originalFirstJetPair source 0)
        (prepared.derivativeBounds 1) (prepared.derivativeBounds 2) := spec.2.2
    rw [h0]
    exact rescaledOriginSeed_phase v hu (originalFirstJetPair source 0)
      (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v source (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v source hs))
      (prepared.derivativeBounds 1) (prepared.derivativeBounds 2)
  have hperiod (j : Fin 3) :
      (∫ t in (0 : ℝ)..physicalPeriod,
        connection (selectedPoissonGauge q spec.2.1.1 spec.1 prepared.sector)
          (t • EuclideanSpace.single j 1) j)=physicalPeriod*((prepared.sector.choices j).winding : ℝ) := by
    have h := selectedPoissonGauge_connection_period q spec.2.1.1 spec.1 hqunit prepared.sector j 0
    simp only [zero_add] at h
    have href : (∫ t in (0 : ℝ)..physicalPeriod,
        connection q (t • EuclideanSpace.single j 1) j)=0 :=
      sourcePeriodicReference_connection_period v hv hu hp (originalFirstJetPair source 0)
      (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v source (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v source hs))
      (prepared.derivativeBounds 1) (prepared.derivativeBounds 2) eta collar.1
      (Metric.closedBall center radius) hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin j
    rw [href,zero_add] at h
    exact h
  refine ⟨prepared,hrun,?_,selectedPoissonGauge_periodic q spec.2.1.1 spec.1 prepared.sector,
    selectedPoissonGauge_solenoidal q spec.2.1.1 spec.1 hqunit prepared.sector,?_,?_,?_,
    hsector.2.1,hsector.2.2.1,hperiod,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨selectedPoissonGauge_contDiff q spec.2.1.1 spec.1 prepared.sector,?_⟩
    intro x
    exact ⟨selectedPoissonGauge_norm q spec.2.1.1 spec.1 hqunit prepared.sector x,
      (selectedPoissonGauge_hopf q spec.2.1.1 spec.1 prepared.sector x).trans (spec.2.1.2 x).2⟩
  · exact (selectedPoissonGauge_origin q spec.2.1.1 spec.1 prepared.sector).trans spec.2.2
  · exact selectedPoissonGauge_mean q spec.2.1.1 spec.1 hqunit prepared.sector
  · exact selectedPoissonGauge_mean_cell q spec.2.1.1 spec.1 hqunit prepared.sector hsector
  · intro j
    rw [hperiod j,mul_comm physicalPeriod]
    simpa [phase] using phase_int_period (0 : ℝ) (prepared.sector.choices j).winding
  · intro hbar j
    change (∫ t in (0 : ℝ)..physicalPeriod,
      hbar*connection (selectedPoissonGauge q spec.2.1.1 spec.1 prepared.sector)
        (t • EuclideanSpace.single j 1) j)=_
    rw [intervalIntegral.integral_const_mul,hperiod]
    ring
  · rw [selectedPoissonGauge_origin q spec.2.1.1 spec.1 prepared.sector]
    exact hqchart
  · intro r hr hur hpr hsr hhr hrchart hm
    exact selectedPoissonGauge_unique_chart v hv q spec.2.1.1 spec.1 hqunit
      (fun x => (spec.2.1.2 x).2) prepared.sector hsector chart hqchart r hr hur hhr hpr hsr hrchart hm
  · intro target htarget
    have hchosen := rescaledOriginChart_valid v (originalFirstJetPair source 0)
      (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v source (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v source hs))
      (prepared.derivativeBounds 1) (prepared.derivativeBounds 2)
    have h0 : selectedPoissonGauge q spec.2.1.1 spec.1 prepared.sector 0=
        exactChartSeed chart (sourceQuaternion v 0) :=
      (selectedPoissonGauge_origin q spec.2.1.1 spec.1 prepared.sector).trans spec.2.2
    obtain ⟨hRs,hRpoint,hRp,hRsol,hRA,_hR0,hRchart⟩ := seedChartTransfer_spec chart target
      (sourceQuaternion v 0) rfl ((spinOfVector_norm _).trans (hu 0)) hchosen htarget
      (selectedPoissonGauge q spec.2.1.1 spec.1 prepared.sector)
      (selectedPoissonGauge_contDiff q spec.2.1.1 spec.1 prepared.sector)
      (selectedPoissonGauge_norm q spec.2.1.1 spec.1 hqunit prepared.sector)
      (selectedPoissonGauge_periodic q spec.2.1.1 spec.1 prepared.sector)
      (selectedPoissonGauge_solenoidal q spec.2.1.1 spec.1 hqunit prepared.sector) h0
    refine ⟨⟨hRs,?_⟩,hRp,hRsol,hRA,hRchart⟩
    intro x
    exact ⟨(hRpoint x).1,((hRpoint x).2.trans
      (selectedPoissonGauge_hopf q spec.2.1.1 spec.1 prepared.sector x)).trans (spec.2.1.2 x).2⟩
  · exact selectedPoissonGauge_integer_unique q prepared.sector hsector

example (x : SpatialPoint) (j : Fin 3) :
    (fun _ : SpatialPoint => (-2 : ℝ)) x=
      (fun _ : SpatialPoint => (-2 : ℝ)) 0 :=
  physicalClosed_divFree_constant (fun _ _ => (-2 : ℝ)) (fun _ => contDiff_const)
    (fun _ _ _ => rfl) (by intro x i j; simp [spatialWordPartial])
    (by intro x; simp [spatialWordPartial]) j x

example :
    realGaugeLinear (fun j => if j=0 then -2 else if j=2 then 3 else 0)
      (latticeShift (Pi.single 0 1))= -2*physicalPeriod := by
  rw [realGaugeLinear_latticeBasis]
  norm_num
  ring

example : HasSeedChartPhase .north (1 : Quaternion ℝ) := by norm_num [HasSeedChartPhase]
example : HasSeedChartPhase .south (⟨0,0,1,0⟩ : Quaternion ℝ) := by norm_num [HasSeedChartPhase]
example : ¬ HasSeedChartPhase .north (-1 : Quaternion ℝ) := by norm_num [HasSeedChartPhase]
example : ¬ HasSeedChartPhase .south (⟨0,0,-1,0⟩ : Quaternion ℝ) := by norm_num [HasSeedChartPhase]

example (x : SpatialPoint) (j : Fin 3) :
    connection (windingLift (fun _ => (-2 : ℤ)) 1) x j-
      connection (windingLift (0 : SpatialFrequency) 1) x j= -2 := by
  let v : SpatialPoint → SpatialPoint := fun _ => WithLp.toLp 2 ![1,0,0]
  have hh (n : SpatialFrequency) (y : SpatialPoint) :
      hopf (windingLift n 1 y)=spinOfVector (v y) := by
    rw [windingLift_hopf]
    ext <;> simp [hopf,iAxis,spinOfVector,v]
  have h := sameSource_solenoidal_connection_difference_constant v contDiff_const
    (windingLift 0 1) (windingLift (fun _ => -2) 1)
    (contDiff_windingLift 0 1) (contDiff_windingLift (fun _ => -2) 1)
    (windingLift_norm 0 1 (by simp)) (windingLift_norm (fun _ => -2) 1 (by simp))
    (windingLift_periodic 0 1) (windingLift_periodic (fun _ => -2) 1)
    (hh 0) (hh (fun _ => -2))
    (windingLift_solenoidal 0 1 (by simp)) (windingLift_solenoidal (fun _ => -2) 1 (by simp)) j x
  have hn := windingLift_velocity (fun _ => (-2 : ℤ)) 1 (by simp) 1 0 j
  have hz := windingLift_velocity (0 : SpatialFrequency) 1 (by simp) 1 0 j
  change (1 : ℝ)*connection _ 0 j=1*((-2 : ℤ) : ℝ) at hn
  change (1 : ℝ)*connection _ 0 j=1*((0 : ℤ) : ℝ) at hz
  simp only [one_mul,Int.cast_zero,Int.cast_neg,Int.cast_ofNat] at hn hz
  rw [h,hn,hz,sub_zero]

example : seedChartTransition .north .south (⟨0,-7/25,24/25,0⟩ : Quaternion ℝ)=iAxis := by
  have h9 : Real.sqrt (9 : ℝ)=3 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have h16 : Real.sqrt (16 : ℝ)=4 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have h25 : Real.sqrt (25 : ℝ)=5 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hN : exactChartSeed .north (⟨0,-7/25,24/25,0⟩ : Quaternion ℝ)=⟨3/5,0,0,-4/5⟩ := by
    ext <;> norm_num [exactChartSeed,northSeed,Real.sqrt_div,h9,h25]
  have hS : exactChartSeed .south (⟨0,-7/25,24/25,0⟩ : Quaternion ℝ)=⟨0,3/5,4/5,0⟩ := by
    ext <;> norm_num [exactChartSeed,southSeed,Real.sqrt_div,h16,h25]
  unfold seedChartTransition
  rw [hN,hS]
  ext <;> norm_num [iAxis]

end QuantumFluidAdvantageTests.ClebschComputableGauge


set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ContDiff Quaternion
namespace QuantumAlgorithmOpenQuestion.OpenQuestions.ClebschComputableGauge

-- Original all-multiindex source promises and physical support geometry.
-- This consumer requests a rational UNIT address, hence targets the actual
-- physical point L*a. Arbitrary rational physical X remains a separate task.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v)
    (hunit : ∀ x, ‖v x‖=1) (hperiod : IsPeriodicField v)
    (program : RationalJetSource) (hprogram : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ physicalPeriod) → ∀ j,
      |(program ((a,alpha),b) j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (rationalSpatialPoint a) j| ≤ (2^b : ℝ)⁻¹)
    (bounds : ℕ → ℚ) (hbounds : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x → ‖spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ))
    (center : SpatialPoint) (radius : ℝ)
    (hball : ∀ x∈closedBall center radius, InFundamentalCube x)
    (gap : ℚ) (hgap : 0<gap)
    (hseparation : ∀ x∈closedBall center radius, ∀ y, OnCubeBoundary y → (gap : ℝ) ≤ ‖x-y‖)
    (hconstant : ∀ x y, InFundamentalCube x → InFundamentalCube y →
      x∉closedBall center radius → y∉closedBall center radius → v x=v y)
    (address : Fin 3 → ℚ) (eps : ℚ) (heps : 0<eps) :
    ∃ prepared values,
      cachedMeanPreparationRun program bounds=some prepared ∧
      sourceConnectionSamplingFromGap program bounds gap address eps=some (prepared,values) ∧
      ∀ j : Fin 3, |(values j : ℝ)-physicalPeriod*connection
        (preparedPeriodicReference v hv hunit program hprogram prepared (referenceUnitCollar gap))
        (physicalPeriod • rationalSpatialPoint address) j| ≤ (eps : ℝ)/2 := by
  have collar := referenceUnitCollar_spec gap hgap
  have margin : 7*(referenceUnitCollar gap : ℝ) ≤ (gap : ℝ)/2 := by
    have h : ((7*referenceUnitCollar gap : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
    simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
  exact sourceConnectionSamplingRun_correct v hv hunit hperiod program hprogram bounds hbounds
    (referenceUnitCollar gap) collar.1 (by linarith [collar.2.1]) (closedBall center radius) hball
    (gap : ℝ) (Rat.cast_pos.mpr hgap) hseparation hconstant margin address eps heps

-- All quaternion basis signs and a genuinely nonunit approximate center.
example : rationalConnectionForwardSample ⟨1,0,0,0⟩ ⟨0,1,0,0⟩ 1=1 := by norm_num [rationalConnectionForwardSample]
example : rationalConnectionForwardSample ⟨0,1,0,0⟩ ⟨1,0,0,0⟩ 1=-1 := by norm_num [rationalConnectionForwardSample]
example : rationalConnectionForwardSample ⟨0,0,1,0⟩ ⟨0,0,0,1⟩ 1=1 := by norm_num [rationalConnectionForwardSample]
example : rationalConnectionForwardSample ⟨0,0,0,1⟩ ⟨0,0,1,0⟩ 1=-1 := by norm_num [rationalConnectionForwardSample]
example : rationalConnectionForwardSample ⟨2,0,0,0⟩ ⟨2,1,0,0⟩ 1=2 := by norm_num [rationalConnectionForwardSample]

example : rationalUnitWrap ![-1/4,1,5/4]=![3/4,0,1/4] := by
  funext j
  fin_cases j <;> norm_num [rationalUnitWrap]

example : rationalUnitWrap (rationalUnitNeighbor ![7/8,0,0] (1/4) 0)=![1/8,0,0] := by
  funext j
  fin_cases j <;> norm_num [rationalUnitWrap,rationalUnitNeighbor]

-- Large tolerance triggers the explicit spacing/accuracy cap branches.
example : connectionSampleSpacing 0 128=1/4 ∧ connectionSampleAccuracy 0 0 128=1/2 := by
  norm_num [connectionSampleSpacing,connectionSampleAccuracy]

example : connectionSampleExecution (fun _ _ => some (⟨1,0,0,0⟩ : Quaternion ℚ))
    0 0 ![-1/4,1,5/4] 128=some (fun _ => 0) := by
  norm_num [connectionSampleExecution,connectionSampleSpacing,connectionSampleAccuracy,
    rationalConnectionForwardSample]
  funext j
  fin_cases j <;> rfl

end QuantumAlgorithmOpenQuestion.OpenQuestions.ClebschComputableGauge

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ContDiff Quaternion
namespace QuantumAlgorithmOpenQuestion.OpenQuestions.ClebschComputableGauge

-- Full literal original-source promises and physical closed-ball geometry.
-- Output is the actual mean-zero Poisson phase at all rational unit addresses.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v)
    (hunit : ∀ x, ‖v x‖=1) (hperiod : IsPeriodicField v)
    (program : RationalJetSource) (hprogram : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ physicalPeriod) → ∀ j,
      |(program ((a,alpha),b) j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (rationalSpatialPoint a) j| ≤ (2^b : ℝ)⁻¹)
    (bounds : ℕ → ℚ) (hbounds : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x → ‖spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ))
    (center : SpatialPoint) (radius : ℝ)
    (hball : ∀ x∈closedBall center radius, InFundamentalCube x)
    (gap : ℚ) (hgap : 0<gap)
    (hseparation : ∀ x∈closedBall center radius, ∀ y, OnCubeBoundary y → (gap : ℝ) ≤ ‖x-y‖)
    (hconstant : ∀ x y, InFundamentalCube x → InFundamentalCube y →
      x∉closedBall center radius → y∉closedBall center radius → v x=v y)
    (tolerance : ℚ) (ht : 0<tolerance) (ht1 : tolerance ≤ 1/64) :
    ∃ result, automaticGeneralPoissonFromGap program bounds gap tolerance=some result ∧
      cachedMeanPreparationRun program bounds=some result.preparation.prepared ∧
      result.beta=rationalPoissonBetaList result.preparation.coefficients ∧
      result.preparation.HasParameters (referenceUnitCollar gap) tolerance ∧
      result.preparation.NumericalCertificate tolerance ∧
      let eta := referenceUnitCollar gap
      let collar := referenceUnitCollar_spec gap hgap
      let margin : 7*(eta : ℝ) ≤ (gap : ℝ)/2 := by
        have h : ((7*eta : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
        simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
      let q := preparedPeriodicReference v hv hunit program hprogram result.preparation.prepared eta
      let spec := sourcePeriodicReference_spec v hv hunit hperiod (originalFirstJetPair program 0)
        (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v program (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v program hprogram))
        (result.preparation.prepared.derivativeBounds 1) (result.preparation.prepared.derivativeBounds 2)
        eta collar.1 (closedBall center radius) hball (gap : ℝ) (Rat.cast_pos.mpr hgap) hseparation hconstant margin
      ∀ address : Fin 3 → ℚ,
        |(generalPoissonStateValue result address : ℝ)-
          normalizedConnectionPoisson q spec.2.1.1 spec.1 (rationalSpatialPoint address)| ≤ (tolerance : ℝ)/2 := by
  exact automaticGeneralPoissonFromGap_correct v hv hunit hperiod program hprogram bounds hbounds
    gap hgap (closedBall center radius) hball hseparation hconstant tolerance ht ht1

-- DC remains zero even if its three connection coefficients are arbitrary.
example (coefficient : Fin 3 → RationalCircleSample) : rationalPoissonBeta 0 coefficient=(0,0) :=
  rationalPoissonBeta_zero coefficient

example : rationalPoissonBeta ![1,0,0] (fun _ => (2,3))=(-3,2) := by
  norm_num [rationalPoissonBeta,rationalFrequencyEnergy,Fin.sum_univ_three,Matrix.cons_val_two]

example : rationalPoissonBeta ![-1,0,0] (fun _ => (2,3))=(3,-2) := by
  norm_num [rationalPoissonBeta,rationalFrequencyEnergy,Fin.sum_univ_three,Matrix.cons_val_two]

example : (sourceFrequencyGrid 0).length=1 ∧ (sourceFrequencyGrid 1).length=27 := by
  rw [sourceFrequencyGrid_length,sourceFrequencyGrid_length]
  norm_num

example (c : Fin 3 → RationalCircleSample) :
    ¬ (([(0,c),(0,c)] : RationalFourierCoefficientList).map Prod.fst).Nodup := by simp

-- Mode-hat=2 has norm 2. The perturbation estimate must still apply.
example : ‖(1 : ℂ)*2/(physicalPeriod : ℂ)-(1 : ℂ)*1/(physicalPeriod : ℂ)‖ ≤ (3 : ℝ)/5 := by
  have hL : 5<physicalPeriod := by dsimp only [physicalPeriod]; linarith [Real.pi_gt_three]
  have h := poissonTerm_approximation_error 1 1 1 2 1 0 1 physicalPeriod 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hL (by norm_num)
  norm_num at h ⊢
  exact h

end QuantumAlgorithmOpenQuestion.OpenQuestions.ClebschComputableGauge

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ContDiff Quaternion
namespace QuantumAlgorithmOpenQuestion.OpenQuestions.ClebschComputableGauge

-- Original all-multiindex source promises, physical support ball/gap,
-- automatic state and actual gauge values at all rational PHYSICAL X.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v)
    (hunit : ∀ x, ‖v x‖=1) (hperiod : IsPeriodicField v)
    (program : RationalJetSource) (hprogram : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ physicalPeriod) → ∀ j,
      |(program ((a,alpha),b) j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (rationalSpatialPoint a) j| ≤ (2^b : ℝ)⁻¹)
    (bounds : ℕ → ℚ) (hbounds : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x → ‖spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ))
    (center : SpatialPoint) (radius : ℝ)
    (hball : ∀ x∈closedBall center radius, InFundamentalCube x)
    (gap : ℚ) (hgap : 0<gap)
    (hseparation : ∀ x∈closedBall center radius, ∀ y, OnCubeBoundary y → (gap : ℝ) ≤ ‖x-y‖)
    (hconstant : ∀ x y, InFundamentalCube x → InFundamentalCube y →
      x∉closedBall center radius → y∉closedBall center radius → v x=v y)
    (tolerance : ℚ) (ht : 0<tolerance) :
    ∃ result, automaticSourceGaugeFromGap program bounds gap tolerance=some result ∧
      cachedMeanPreparationRun program bounds=some result.preparation.prepared ∧
      result.beta=rationalPoissonBetaList result.preparation.coefficients ∧
      result.preparation.HasParameters (referenceUnitCollar gap) (physicalPoissonValueTolerance (gaugePhysicalValueAccuracy tolerance)) ∧
      result.preparation.NumericalCertificate (physicalPoissonValueTolerance (gaugePhysicalValueAccuracy tolerance)) ∧
      let eta := referenceUnitCollar gap
      let collar := referenceUnitCollar_spec gap hgap
      let margin : 7*(eta : ℝ) ≤ (gap : ℝ)/2 := by
        have h : ((7*eta : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
        simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
      let q := preparedPeriodicReference v hv hunit program hprogram result.preparation.prepared eta
      let spec := sourcePeriodicReference_spec v hv hunit hperiod (originalFirstJetPair program 0)
        (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v program (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v program hprogram))
        (result.preparation.prepared.derivativeBounds 1) (result.preparation.prepared.derivativeBounds 2)
        eta collar.1 (closedBall center radius) hball (gap : ℝ) (Rat.cast_pos.mpr hgap) hseparation hconstant margin
      (∀ X : Fin 3 → ℚ, ∃ out,
        sourceGaugePhysicalValue program gap result X tolerance=some out ∧
        ‖rationalQuaternionCast out-selectedPoissonGauge q spec.2.1.1 spec.1
          result.preparation.prepared.sector (rationalSpatialPoint X)‖ ≤ (tolerance : ℝ)/2) ∧ ∀ w : List (Fin 3), w.length ≤ 3 → ∀ u : SpatialPoint,
        ‖spatialWordPartial (fun y => selectedPoissonGauge q spec.2.1.1 spec.1
          result.preparation.prepared.sector (physicalPeriod • y)) w u‖ ≤
            (cachedGaugeWordMajorant eta result.preparation.prepared w.length : ℝ) := by
  obtain ⟨r,hout,hrun,hbeta,hparameters,hcertificate,hpoint⟩ := automaticSourceGaugeFromGap_correct
    v hv hunit hperiod program hprogram bounds hbounds gap hgap (closedBall center radius) hball
    hseparation hconstant tolerance ht
  refine ⟨r,hout,hrun,hbeta,hparameters,hcertificate,?_⟩
  dsimp only
  refine ⟨hpoint,?_⟩
  intro w hw u
  have collar := referenceUnitCollar_spec gap hgap
  have margin : 7*(referenceUnitCollar gap : ℝ) ≤ (gap : ℝ)/2 := by
    have h : ((7*referenceUnitCollar gap : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
    simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
  exact materializeReferencePreparation_gauge_word_bound v hv hunit hperiod program hprogram bounds hbounds
    r.preparation.prepared hrun (referenceUnitCollar gap) collar.1 (by linarith [collar.2.1])
    (closedBall center radius) hball (gap : ℝ) (Rat.cast_pos.mpr hgap) hseparation hconstant margin w hw u

example (r : GeneralPoissonValueState) (tolerance : ℚ) : generalPoissonPhysicalPhaseValue r 0 tolerance=0 := by
  have ha (ell : ℚ) : rationalPhysicalPoissonAddress (0 : Fin 3 → ℚ) ell=0 := by
    funext j
    change (0 : ℚ)/_=0
    exact zero_div _
  dsimp only [generalPoissonPhysicalPhaseValue]
  rw [ha,sub_self]

example : physicalPoissonValueTolerance 1=1/64 ∧ physicalPoissonValueTolerance (1/1024)=1/4096 := by
  norm_num [physicalPoissonValueTolerance]

example : gaugePhysicalValueAccuracy 1=1/64 ∧ gaugePhysicalValueAccuracy (1/1024)=1/16384 := by
  norm_num [gaugePhysicalValueAccuracy]

-- Exact winding angle for a negative sector and large negative physical X.
example : rationalWindingAngle ![-2,1,3] ![-1000000,1/3,-5/4]=2000000+1/3-15/4 := by
  norm_num [rationalWindingAngle,Fin.sum_univ_three,Matrix.cons_val_two]

-- Left and right quaternion multiplication differ at the j seed.
private def physicalGaugeTestJSeed : Quaternion ℚ := ⟨0,0,1,0⟩
example : rationalCircleQuaternion (0,1)*physicalGaugeTestJSeed=⟨0,0,0,1⟩ := by
  ext <;> norm_num [rationalCircleQuaternion,physicalGaugeTestJSeed]
example : physicalGaugeTestJSeed*rationalCircleQuaternion (0,1)=⟨0,0,0,-1⟩ := by
  ext <;> norm_num [rationalCircleQuaternion,physicalGaugeTestJSeed]

-- Rational normalization across upper, negative and integer faces.
example (ell : ℚ) (he : 0<ell) (he1 : ell ≤ 1) :
    rationalUnitWrap (rationalPhysicalPoissonAddress
      ![fourierPeriodExecution ell*(5/4),fourierPeriodExecution ell*(-1/4),fourierPeriodExecution ell] ell)=![1/4,3/4,0] := by
  let length := fourierPeriodExecution ell
  have hl : length≠0 := by
    have h : (0 : ℝ)<length := lt_trans (by norm_num) (fourierPeriodExecution_gt_five ell he he1)
    exact_mod_cast h.ne'
  have ha : rationalPhysicalPoissonAddress ![length*(5/4),length*(-1/4),length] ell=![5/4,-1/4,1] := by
    funext j
    fin_cases j
    · change length*(5/4)/length=5/4
      field_simp [hl]
    · change length*(-1/4)/length=-1/4
      field_simp [hl]
    · change length/length=1
      exact div_self hl
  rw [ha]
  funext j
  fin_cases j <;> norm_num [rationalUnitWrap]


-- A zero Poisson modulus does not erase the integer phase derivatives.
example : gaugePositivePhaseModulus 0 ![-2,0,0] 1=14 := by
  norm_num [gaugePositivePhaseModulus,gaugeWindingSize,Fin.sum_univ_three,Matrix.cons_val_two]

example : gaugeWordMajorant (fun r => if r=0 then 1 else 0) 0 ![-2,0,0] 3=2744 := by
  norm_num [gaugeWordMajorant,phaseWordMajorant,gaugePositivePhaseModulus,gaugeWindingSize,
    Fin.sum_univ_three,Matrix.cons_val_two,Finset.sum_range_succ]

example (f : SpatialPoint → ℂ) (hf : Continuous f) (hp : IsUnitPeriodicField f) :
    HasSum (fun k : SpatialFrequency => ‖unitFourierCoefficient f hf hp k‖^2)
      (∫ u : Fin 3 → ℝ in Set.pi Set.univ (fun _ => Ioc (0 : ℝ) 1), ‖f (WithLp.toLp 2 u)‖^2) :=
  unitFourierCoefficient_parseval f hf hp

-- Literal value/derivative energy consumers, retaining the DC value error.
example (f : SpatialPoint → ℂ) (hf : ContDiff ℝ ∞ f) (hp : IsUnitPeriodicField f)
    (a : SpatialFrequency → ℂ) (N : ℕ) :
    HasSum (fun k : SpatialFrequency =>
      ‖unitFourierCoefficient f hf.continuous hp k-(if k∈Finset.Icc (-N : SpatialFrequency) N then a k else 0)‖^2)
      (∫ u : Fin 3 → ℝ in Set.pi Set.univ (fun _ => Ioc (0 : ℝ) 1),
        ‖f (WithLp.toLp 2 u)-unitFourierTruncation a N (WithLp.toLp 2 u)‖^2) :=
  unitFourierResidual_parseval f hf hp a N

example (f : SpatialPoint → ℂ) (hf : ContDiff ℝ ∞ f) (hp : IsUnitPeriodicField f) (i : Fin 3) :
    HasSum (fun k : SpatialFrequency => physicalPeriod^6*(k i : ℝ)^6*
      ‖unitFourierCoefficient f hf.continuous hp k‖^2)
      (∫ u : Fin 3 → ℝ in Set.pi Set.univ (fun _ => Ioc (0 : ℝ) 1),
        ‖spatialWordPartial f [i,i,i] (WithLp.toLp 2 u)‖^2) := by
  simpa using unitFourierCoefficient_pure_parseval f hf hp i 3

example (a : SpatialFrequency → ℂ) (N : ℕ) :
    unitFourierCoefficient (unitFourierTruncation a N) (contDiff_unitFourierTruncation a N).continuous
      (unitPeriodic_unitFourierTruncation a N) 0=a 0 := by
  rw [unitFourierCoefficient_truncation]
  simp

example : 1+frequencyEnergy ![1,0,0] ≤ 4*frequencySixthEnergy ![1,0,0]/((0 : ℝ)+1)^4 := by
  have hk : ![1,0,0]∉Finset.Icc (-(0 : SpatialFrequency)) 0 := by
    intro h
    have h0 := (Finset.mem_Icc.mp h).2 0
    norm_num at h0
  simpa only [Nat.cast_zero] using frequencyH1_tail_weight 0 ![1,0,0] hk

-- No small-accuracy input restriction and no positivity promise on P1
-- are needed by the numerical plan itself.
example : finiteGaugeModeAccuracy 100=25/26 := by
  norm_num [finiteGaugeModeAccuracy,finiteGaugeSampleAccuracy]

example : finiteGaugeOutputCutoff 0 1=1 ∧ finiteGaugeCoefficientAccuracy 1 1=1/27648 := by
  norm_num [finiteGaugeOutputCutoff,finiteGaugeCoefficientAccuracy,finitePoissonFrequencyCount]

example (M3 tolerance : ℚ) (hM : 0 ≤ M3) (ht : 0<tolerance) :
    let N := finiteGaugeOutputCutoff M3 tolerance
    48*M3^2/((N : ℚ)+1)^4+4*343*(finitePoissonFrequencyCount N : ℚ)*(1+3*(N : ℚ)^2)*
      (tolerance/(512*(finitePoissonFrequencyCount N : ℚ)*((N : ℚ)+1)))^2 ≤ tolerance^2/4 :=
  finiteGaugeSpectral_H1_budget M3 tolerance hM ht

-- Arbitrary first-order saved data: source/point promises are not decoder inputs.
example (coefficients : List (Vector ℤ 3 × Vector (ℚ × ℚ) 4)) (X : Fin 3 → ℚ)
    (accuracy : ℚ) (ha : 0<accuracy) :
    ‖rationalQuaternionCast (gaugeFourierArtifactValue ⟨coefficients⟩ X accuracy)-
      gaugeFourierArtifactField ⟨coefficients⟩ (rationalSpatialPoint X)‖ ≤ (accuracy : ℝ)/2 :=
  gaugeFourierArtifactValue_error ⟨coefficients⟩ X accuracy ha

example (X : Fin 3 → ℚ) (accuracy : ℚ) :
    gaugeFourierArtifactValue ⟨[]⟩ X accuracy=(0 : Quaternion ℚ) := by
  rfl

example (k : Fin 3 → ℤ) (X : Fin 3 → ℚ) :
    unitFourierMode k (physicalPeriod⁻¹ • rationalSpatialPoint X)=
      complexPhase ((∑ j : Fin 3, (k j : ℚ)*X j : ℚ) : ℝ) :=
  gaugeArtifactPhysicalMode_eq k X

-- Actual automatic source construction, followed by arbitrarily accurate
-- source-free decoding of that same returned finite field.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ x, ‖v x‖=1) (hp : IsPeriodicField v)
    (program : RationalJetSource)
    (hprogram : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ physicalPeriod) → ∀ j,
      |(program ((a,alpha),b) j : ℝ)-
        spatialWordPartial v
          (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
          (rationalSpatialPoint a) j| ≤ (2^b : ℝ)⁻¹)
    (bounds : ℕ → ℚ) (hbounds : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x → ‖spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ))
    (center : SpatialPoint) (radius : ℝ)
    (hball : ∀ x∈Metric.closedBall center radius, InFundamentalCube x)
    (gap : ℚ) (hgap : 0<gap)
    (hseparation : ∀ x∈Metric.closedBall center radius, ∀ y, OnCubeBoundary y → (gap : ℝ) ≤ ‖x-y‖)
    (hconstant : ∀ x y, InFundamentalCube x → InFundamentalCube y →
      x∉Metric.closedBall center radius → y∉Metric.closedBall center radius → v x=v y)
    (tolerance : ℚ) (ht : 0<tolerance) :
    ∃ prepared artifact, cachedMeanPreparationRun program bounds=some prepared ∧
      materializeGaugeFourierArtifactFromGap program prepared gap tolerance=some artifact ∧
      automaticGaugeFourierArtifactFromGap program bounds gap tolerance=some artifact ∧
      ∀ X : Fin 3 → ℚ, ∀ accuracy : ℚ, 0<accuracy →
        ‖rationalQuaternionCast (gaugeFourierArtifactValue artifact X accuracy)-
          gaugeFourierArtifactField artifact (rationalSpatialPoint X)‖ ≤ (accuracy : ℝ)/2 := by
  obtain ⟨prepared,artifact,hrun,hmaterialize,hauto⟩ := automaticGaugeFourierArtifactFromGap_success
    v hv hu hp program hprogram bounds hbounds gap hgap (Metric.closedBall center radius)
    hball hseparation hconstant tolerance ht
  exact ⟨prepared,artifact,hrun,hmaterialize,hauto,fun X accuracy ha =>
    gaugeFourierArtifactValue_error artifact X accuracy ha⟩


-- Ordinary physical H1 uses the unnormalized Euclidean cube volume,
-- including the value term and every real coordinate derivative.
example (f : QuaternionField) : physicalFieldH1Energy f=
    (∫ X : SpatialPoint in {x | InFundamentalCube x}, ‖f X‖^2)+
      ∑ i : Fin 3, ∫ X : SpatialPoint in {x | InFundamentalCube x}, ‖spatialWordPartial f [i] X‖^2 := by
  simp only [physicalFieldH1Energy,physicalCubeIntegral_eq_volume]

example (f : QuaternionField) (hf : ContDiff ℝ ∞ f) :
    physicalFieldH1Energy f=physicalPeriod^3*unitFieldH1Energy (fun u => f (physicalPeriod • u)) :=
  physicalFieldH1Energy_scale f hf

example (artifact : RationalGaugeFourierArtifact) :
    ContDiff ℝ ∞ (gaugeFourierArtifactField artifact) ∧
      ∀ X n, gaugeFourierArtifactField artifact (X+latticeShift n)=gaugeFourierArtifactField artifact X :=
  ⟨gaugeFourierArtifactField_contDiff artifact,gaugeFourierArtifactField_periodic artifact⟩

-- No zero-frequency coefficient error is discarded by the H1 split.
example (f : SpatialPoint → ℂ) (hf : ContDiff ℝ ∞ f) (hp : IsUnitPeriodicField f)
    (a : SpatialFrequency → ℂ) :
    unitFourierH1Energy (unitFourierResidual f a 0)=
      ‖unitFourierCoefficient f hf.continuous hp 0-a 0‖^2+
        unitFourierH1TailEnergy f hf.continuous hp 0 := by
  rw [unitFourierResidual_H1_split f hf hp a 0]
  simp [frequencyEnergy]

-- A complex approximation need not have Hermitian coefficients: its
-- actual real part contracts both the value and derivative energies.
example (a : SpatialFrequency → ℂ) (N : ℕ) :
    unitFieldH1Energy (fun u => (unitFourierTruncation a N u).re) ≤
      unitFieldH1Energy (unitFourierTruncation a N) :=
  unitFieldH1Energy_re_le _ (contDiff_unitFourierTruncation a N)

-- Literal original all-multiindex program promises and physical ball/gap
-- produce the same saved artifact for H1 approximation and source-free
-- point decoding. Decoder precision is distinct from producer precision.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ x, ‖v x‖=1) (hp : IsPeriodicField v)
    (program : RationalJetSource)
    (hprogram : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ physicalPeriod) → ∀ j,
      |(program ((a,alpha),b) j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (rationalSpatialPoint a) j| ≤ (2^b : ℝ)⁻¹)
    (bounds : ℕ → ℚ) (hbounds : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x → ‖spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ))
    (center : SpatialPoint) (radius : ℝ)
    (hball : ∀ x∈Metric.closedBall center radius, InFundamentalCube x)
    (gap : ℚ) (hgap : 0<gap)
    (hseparation : ∀ x∈Metric.closedBall center radius, ∀ y, OnCubeBoundary y → (gap : ℝ) ≤ ‖x-y‖)
    (hconstant : ∀ x y, InFundamentalCube x → InFundamentalCube y →
      x∉Metric.closedBall center radius → y∉Metric.closedBall center radius → v x=v y)
    (tolerance : ℚ) (ht : 0<tolerance) :
    ∃ prepared artifact, cachedMeanPreparationRun program bounds=some prepared ∧
      automaticGaugeFourierArtifactFromGap program bounds gap tolerance=some artifact ∧
      ContDiff ℝ ∞ (gaugeFourierArtifactField artifact) ∧
      IsPeriodicField (gaugeFourierArtifactField artifact) ∧
      let eta := referenceUnitCollar gap
      let collar := referenceUnitCollar_spec gap hgap
      let margin : 7*(eta : ℝ) ≤ (gap : ℝ)/2 := by
        have h : ((7*eta : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
        simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
      let q := preparedPeriodicReference v hv hu program hprogram prepared eta
      let spec := sourcePeriodicReference_spec v hv hu hp (originalFirstJetPair program 0)
        (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v program (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v program hprogram))
        (prepared.derivativeBounds 1) (prepared.derivativeBounds 2)
        eta collar.1 (Metric.closedBall center radius) hball (gap : ℝ) (Rat.cast_pos.mpr hgap)
        hseparation hconstant margin
      let Q := selectedPoissonGauge q spec.2.1.1 spec.1 prepared.sector
      let error := fun X => Q X-gaugeFourierArtifactField artifact X
      Real.sqrt ((∫ X : SpatialPoint in {x | InFundamentalCube x}, ‖error X‖^2)+
        ∑ i : Fin 3, ∫ X : SpatialPoint in {x | InFundamentalCube x}, ‖spatialWordPartial error [i] X‖^2) ≤
          (tolerance : ℝ)/2 ∧
      ∀ X : Fin 3 → ℚ, ∀ accuracy : ℚ, 0<accuracy →
        ‖rationalQuaternionCast (gaugeFourierArtifactValue artifact X accuracy)-
          gaugeFourierArtifactField artifact (rationalSpatialPoint X)‖ ≤ (accuracy : ℝ)/2 := by
  obtain ⟨prepared,artifact,hrun,hauto,hcert⟩ := automaticGaugeFourierArtifactFromGap_H1_correct
    v hv hu hp program hprogram bounds hbounds gap hgap (Metric.closedBall center radius)
    hball hseparation hconstant tolerance ht
  refine ⟨prepared,artifact,hrun,hauto,gaugeFourierArtifactField_contDiff artifact,
    gaugeFourierArtifactField_periodic artifact,?_⟩
  dsimp only at hcert ⊢
  refine ⟨?_,hcert.2.2⟩
  simpa only [physicalFieldH1Energy,physicalCubeIntegral_eq_volume] using hcert.2.1


-- Original physical queries and every multi-index are consequences, not source promises.
example (c : Nat.Partrec.Code) :
    ∀ (X : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (X i : ℝ) ∧ (X i : ℝ) ≤ physicalPeriod) → ∀ j,
      |(floorProgramJetSource c ((X,alpha),b) j : ℝ)-
        sourceCanonicalJet (floorPeriodicSpin (floorProgramAmplitude c : ℝ)) alpha
          (rationalSpatialPoint X) j| ≤ (2^b : ℝ)⁻¹ :=
  floorProgramJetSource_accurate c

example (c : Nat.Partrec.Code) :
    ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ X,
      InFundamentalCube X →
      ‖sourceCanonicalJet (floorPeriodicSpin (floorProgramAmplitude c : ℝ)) alpha X‖ ≤
        (floorSourceJetBound (∑ i : Fin 3, alpha i) : ℝ) :=
  floorProgramJetSource_bounds c

-- A second spatial derivative retains the p'' g' term, including on the flat boundary.
example (a : ℝ) (X : SpatialPoint) (i : Fin 3) :
    floorJetEval a X (floorJetWord (.flat 0) [i,i])=
      4*(X i-3)^2*iteratedDeriv 2 expNegInvGlue (floorBumpArgument X)-
        2*iteratedDeriv 1 expNegInvGlue (floorBumpArgument X) := by
  simp [floorJetWord,floorJetDiff,floorJetEval,floorBumpDerivativeExpr]
  ring

example (n : ℕ) (t : ℚ) : floorFlatApproximation n 0 t=0 := by
  simp [floorFlatApproximation]

example (c : Nat.Partrec.Code) (b : ℕ) :
    ((floorProgramAmplitudePayload c b).1 : ℚ)/((floorProgramAmplitudePayload c b).2 : ℚ)=
      floorProgramAmplitudeApprox c b := floorProgramAmplitudePayload_value c b

-- Literal target is the actual source-built reference, not an arbitrary lift or given mean.
open scoped Classical in
example (c : Nat.Partrec.Code) :
    ⌊physicalCubeMean (fun X => connection
      (sourcePeriodicReference (floorPeriodicSpin (floorProgramAmplitude c : ℝ))
        (floorPeriodicSpin_contDiff _) (floorPeriodicSpin_norm _)
        (originalFirstJetPair (floorProgramJetSource c) 0)
        ((floorProgramJetSource_accurate c).first.legacy)
        (floorSourceJetBound 1) (floorSourceJetBound 2) (1/14)) X 1)⌋=
      if (Nat.Partrec.Code.eval c 0).Dom then (-1 : ℤ) else 0 :=
  floorProgramReferenceMean_floor c

example : ¬ComputablePred (fun c : Nat.Partrec.Code =>
    ⌊floorProgramReferenceMean c⌋=(-1 : ℤ)) := floorProgramReferenceMean_not_computable_pred

-- Executions exercise the bounded program branch, outside-support jets, and a nonconstant source.
#eval floorProgramAmplitudePayload Nat.Partrec.Code.zero 0 == (0,1)
#eval floorProgramAmplitudePayload Nat.Partrec.Code.zero 1 == (1,32)
#eval (List.ofFn (floorProgramJetSource Nat.Partrec.Code.zero (((fun _ => 0),(fun _ => 0)),4))) == [1,0,0]
#eval (List.ofFn (floorProgramJetSource Nat.Partrec.Code.zero (((fun _ => 0),(fun j => if j=0 then 2 else 0)),4))) == [0,0,0]
#eval floorProgramJetSource Nat.Partrec.Code.zero (((fun _ => 3),(fun _ => 0)),12) 2 < 0


-- Uniform machine generation: the fixed angle is a finite payload, not a function oracle.
example : ∃ generate : FloorRationalCode → Nat.Partrec.Code,
    Computable generate ∧ ∀ x t : FloorRationalCode,
      Nat.Partrec.Code.eval (generate x) (Encodable.encode t)=
        Part.some (Encodable.encode (floorRationalCisCode (x,t))) := by
  obtain ⟨generate,hgenerate,heval⟩ := floorPartrecCodeFamily
    (fun x t : FloorRationalCode => Part.some (floorRationalCisCode (x,t)))
    primrec_floorRationalCisCode.to_comp
  refine ⟨generate,hgenerate,?_⟩
  intro x t
  simpa using heval x t

-- One code covers every derivative order and the flat boundary p=0 as well as p<0.
example : ∃ machine : Nat.Partrec.Code, ∀ (n : ℕ) (p t : FloorRationalCode),
    0<floorRationalCodeValue t → ∃ result : FloorRationalCode,
      Nat.Partrec.Code.eval machine (Encodable.encode (n,(p,t)))=Part.some (Encodable.encode result) ∧
      |(floorRationalCodeValue result : ℝ)-
        iteratedDeriv n expNegInvGlue (floorRationalCodeValue p : ℝ)| ≤ (floorRationalCodeValue t : ℝ) := by
  obtain ⟨machine,hmachine⟩ := floorFlatApproxCode_encoded
  refine ⟨machine,?_⟩
  intro n p t ht
  refine ⟨floorFlatApproxCode n p t,hmachine n p t,?_⟩
  rw [floorFlatApproxCode_value]
  exact floorFlatApproximation_error n _ _ ht

example : ∃ machine : Nat.Partrec.Code, ∀ n : ℕ,
    Nat.Partrec.Code.eval machine (Encodable.encode n)=Part.some (Encodable.encode (floorCutoffCodeBudget n)) ∧
    ∀ p : FloorRationalCode, |iteratedDeriv n expNegInvGlue (floorRationalCodeValue p : ℝ)| ≤
      (floorCutoffCodeBudget n : ℝ) := by
  obtain ⟨machine,hmachine⟩ := floorCutoffCodeBudget_encoded
  refine ⟨machine,fun n => ⟨hmachine n,?_⟩⟩
  intro p
  rw [floorCutoffCodeBudget_value]
  exact iteratedDeriv_expNegInvGlue_abs_le n _

-- No normalization of the approximate complex value is assumed or performed.
example : ∃ machine : Nat.Partrec.Code, ∀ x t : FloorRationalCode,
    0<floorRationalCodeValue t → floorRationalCodeValue t ≤ 1 →
    ∃ result : FloorCisCodeResult,
      Nat.Partrec.Code.eval machine (Encodable.encode (x,t))=Part.some (Encodable.encode result) ∧
      ‖rationalCircleCast (floorComplexCodeValue result.1.1)-
        complexPhase (floorRationalCodeValue x : ℝ)‖ ≤ (floorRationalCodeValue result.1.2 : ℝ) ∧
      0 ≤ floorRationalCodeValue result.1.2 ∧
      floorRationalCodeValue result.1.2 ≤ floorRationalCodeValue t := by
  obtain ⟨machine,hmachine⟩ := floorRationalCisCode_encoded
  refine ⟨machine,?_⟩
  intro x t ht ht1
  let r := floorRationalCisCode (x,t)
  have hr := floorRationalCisCode_value (x,t)
  have hs := rationalCis_spec (floorRationalCodeValue x) (floorRationalCodeValue t) ht ht1
  refine ⟨r,hmachine (x,t),?_,?_,?_⟩
  · change ‖rationalCircleCast (floorCisCodeResultValue r).value-
      complexPhase (floorRationalCodeValue x : ℝ)‖ ≤ ((floorCisCodeResultValue r).error : ℝ)
    rw [hr]
    exact hs.1
  · change 0 ≤ (floorCisCodeResultValue r).error
    rw [hr]
    exact hs.2.1
  · change (floorCisCodeResultValue r).error ≤ _
    rw [hr]
    exact hs.2.2.1

example : ∃ machine : Nat.Partrec.Code, ∀ x t : FloorRationalCode,
    0 ≤ floorRationalCodeValue x → 0<floorRationalCodeValue t →
    ∃ result : FloorScalarCodeResult,
      Nat.Partrec.Code.eval machine (Encodable.encode (x,t))=Part.some (Encodable.encode result) ∧
      |(floorRationalCodeValue result.1.1 : ℝ)-Real.exp (-(floorRationalCodeValue x : ℝ))| ≤
        (floorRationalCodeValue result.1.2 : ℝ) ∧
      floorRationalCodeValue result.1.2 ≤ floorRationalCodeValue t := by
  obtain ⟨machine,hmachine⟩ := floorRationalNegativeExpCode_encoded
  refine ⟨machine,?_⟩
  intro x t hx ht
  let r := floorRationalNegativeExpCode (x,t)
  have hr := floorRationalNegativeExpCode_value (x,t)
  have hs := rationalNegativeExp_spec (floorRationalCodeValue x) (floorRationalCodeValue t) hx ht
  refine ⟨r,hmachine (x,t),?_,?_⟩
  · change |((floorScalarCodeResultValue r).value : ℝ)-Real.exp (-(floorRationalCodeValue x : ℝ))| ≤
      ((floorScalarCodeResultValue r).error : ℝ)
    rw [hr]
    exact hs.1
  · change (floorScalarCodeResultValue r).error ≤ _
    rw [hr]
    exact hs.2.2.2.2.1

-- One finite code serves every encoded rational input; value, stopping and
-- certified error come from the same returned payload.
example : ∃ machine : Nat.Partrec.Code, ∀ x t : FloorRationalCode,
    0 ≤ floorRationalCodeValue x → floorRationalCodeValue x ≤ 1/2 →
    0<floorRationalCodeValue t → ∃ result : FloorScalarCodeResult,
      Nat.Partrec.Code.eval machine (Encodable.encode (x,t))=Part.some (Encodable.encode result) ∧
      |(floorRationalCodeValue result.1.1 : ℝ)-Real.exp (-(floorRationalCodeValue x : ℝ))| ≤
        (floorRationalCodeValue result.1.2 : ℝ) ∧
      floorRationalCodeValue result.1.2 ≤ floorRationalCodeValue t := by
  obtain ⟨machine,hmachine⟩ := floorReducedNegativeExpCode_encoded
  refine ⟨machine,?_⟩
  intro x t hx hx1 ht
  let r := floorReducedNegativeExpCode (x,t)
  have hr := floorReducedNegativeExpCode_value (x,t)
  refine ⟨r,hmachine (x,t),?_,?_⟩
  · change |((floorScalarCodeResultValue r).value : ℝ)-Real.exp (-(floorRationalCodeValue x : ℝ))| ≤
      ((floorScalarCodeResultValue r).error : ℝ)
    rw [hr]
    exact reducedNegativeExp_error _ _ hx hx1 ht
  · change (floorScalarCodeResultValue r).error ≤ _
    rw [hr]
    exact (reducedNegativeExp_spec _ _ (by rw [abs_of_nonneg hx]; exact hx1) ht).2.2.2.2.1

-- Distinct payloads may have the same value; branches compare values through cross-products.
example : floorRationalCodeValue ((4,2),1)=floorRationalCodeValue ((1,0),0) := by
  norm_num [floorRationalCodeValue]
example : floorRationalCodeValue (floorRationalCodeInv ((2,4),1))=(-1 : ℚ) := by
  rw [floorRationalCodeInv_value]
  norm_num [floorRationalCodeValue]
example : floorRationalCodeValue (floorRationalCodeInv ((5,5),8))=0 := by
  rw [floorRationalCodeInv_value]
  norm_num [floorRationalCodeValue]
example : floorRationalCodeCeil ((2,5),3)=0 := by decide
example : floorRationalCodeCeil ((5,2),3)=1 := by decide

example : floorComplexCodeValue
    (floorComplexCodeSquare (floorRationalCodeNat 0,floorRationalCodeNat 1))=(-1,0) := by
  rw [floorComplexCodeSquare_value]
  norm_num [cisPairSquare,floorComplexCodeValue,floorRationalCodeNat_value]

example : floorComplexCodeValue
    (floorCisTermStepCode ((0,3),0) 2 (floorRationalCodeNat 1,floorRationalCodeNat 2))=(3,-3/2) := by
  rw [floorCisTermStepCode_value]
  norm_num [cisTermStep,floorComplexCodeValue,floorRationalCodeValue,floorRationalCodeNat]

example (a : FloorComplexCode) : floorComplexCodeValue
    (floorCisTermStepCode (floorRationalCodeNat 7) 0 a)=(0,0) := by
  rw [floorCisTermStepCode_value]
  simp [cisTermStep]

#eval floorRationalCodeValue (floorCutoffCodeAt (floorCutoffCodeRow 2) 3) == -2
#eval floorRationalCodeValue (floorCutoffCodeAt (floorCutoffCodeRow 2) 4) == 1
#eval floorRationalCodeValue (floorCutoffCodeAt (floorCutoffCodeRow 2) 5) == 0

end QuantumAlgorithmOpenQuestion.OpenQuestions.ClebschComputableGauge

set_option autoImplicit false
open scoped ContDiff


-- Every original rational point, multi-index, bit precision and component,
-- with actual execution and error carried by the same returned finite payload.
example : ∃ generate : Nat.Partrec.Code → Nat.Partrec.Code, Computable generate ∧
    ∃ bounds : Nat.Partrec.Code,
    (∀ (c : Nat.Partrec.Code) (X : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (X i : ℝ) ∧ (X i : ℝ) ≤ physicalPeriod) → ∀ j : Fin 3,
      ∃ output : FloorRationalCode,
        Nat.Partrec.Code.eval (generate c)
          (Encodable.encode (floorSourceQueryCodeOfOriginal X alpha b j))=
            Part.some (Encodable.encode output) ∧
        floorRationalCodeValue output=floorProgramJetSource c ((X,alpha),b) j ∧
        |(floorRationalCodeValue output : ℝ)-
          sourceCanonicalJet (floorPeriodicSpin (floorProgramAmplitude c : ℝ)) alpha
            (rationalSpatialPoint X) j| ≤ (2^b : ℝ)⁻¹) ∧
    (∀ order, Nat.Partrec.Code.eval bounds (Encodable.encode order)=
      Part.some (Encodable.encode (floorSourceBoundRawCode order)) ∧
      floorRationalCodeValue (floorSourceBoundRawCode order)=floorSourceJetBound order) ∧
    (∀ (c : Nat.Partrec.Code) (alpha : Fin 3 → ℕ), 0<(∑ i : Fin 3, alpha i) →
      ∀ X : SpatialPoint, (∀ i, 0 ≤ X i ∧ X i ≤ physicalPeriod) →
      ‖sourceCanonicalJet (floorPeriodicSpin (floorProgramAmplitude c : ℝ)) alpha X‖ ≤
        (floorRationalCodeValue (floorSourceBoundRawCode (∑ i : Fin 3, alpha i)) : ℝ)) := by
  obtain ⟨generate,hgenerate,bounds,hjets,hbounds⟩ := floorProgramSourceCode_programs
  refine ⟨generate,hgenerate,bounds,?_,?_,?_⟩
  · intro c X alpha b hX j
    let output := floorEncodedJetSource c (floorSourceQueryCodeOfOriginal X alpha b j)
    refine ⟨output,hjets c _,floorEncodedJetSource_original_query c X alpha b j,?_⟩
    rw [floorEncodedJetSource_original_query]
    exact floorProgramJetSource_accurate c X alpha b hX j
  · intro order
    exact ⟨hbounds order,floorSourceBoundRawCode_value order⟩
  · intro c alpha ha X hX
    rw [floorSourceBoundRawCode_value]
    exact floorProgramJetSource_bounds c alpha ha X hX

-- All code inspection is allowed. No halting requirement is imposed outside
-- the exhibited valid inputs, and fixed geometric input data are explicit.
example : ¬∃ machine : Nat.Partrec.Code, ∀ jets bounds c : Nat.Partrec.Code,
    (∀ q : FloorSourceQueryCode, Nat.Partrec.Code.eval jets (Encodable.encode q)=
      Part.some (Encodable.encode (floorEncodedJetSource c q))) →
    (∀ order : ℕ, Nat.Partrec.Code.eval bounds (Encodable.encode order)=
      Part.some (Encodable.encode (floorSourceBoundRawCode order))) →
    Nat.Partrec.Code.eval machine
      (Encodable.encode ((jets,bounds,(3,3,3),1,1) : FloorProgramSourceInputCode))=
      Part.some (Encodable.encode (⌊floorProgramReferenceMean c⌋ : ℤ)) := by
  rintro ⟨machine,hmachine⟩
  apply floorProgramSourceCode_no_floor_machine
  exact ⟨machine,fun jets bounds c h => hmachine jets bounds c h.1 h.2⟩

example (c : Nat.Partrec.Code) :
    ContDiff ℝ ∞ (floorPeriodicSpin (floorProgramAmplitude c : ℝ)) ∧
    IsPeriodicField (floorPeriodicSpin (floorProgramAmplitude c : ℝ)) ∧
    (∀ X, ‖floorPeriodicSpin (floorProgramAmplitude c : ℝ) X‖=1) ∧
    (∀ X ∈ Metric.closedBall floorFamilyCenter 1, ∀ Y, OnCubeBoundary Y → 1 ≤ ‖X-Y‖) ∧
    (∀ X Y, InFundamentalCube X → InFundamentalCube Y →
      X∉Metric.closedBall floorFamilyCenter 1 → Y∉Metric.closedBall floorFamilyCenter 1 →
      floorPeriodicSpin (floorProgramAmplitude c : ℝ) X=floorPeriodicSpin (floorProgramAmplitude c : ℝ) Y) :=
  ⟨floorPeriodicSpin_contDiff _,floorPeriodicSpin_periodic _,floorPeriodicSpin_norm _,
    floorFamilyBall_gap,floorPeriodicSpin_constant_off_ball _⟩

example (q : ℚ) : ∃ raw : FloorRationalCode, floorRationalCodeValue raw=q :=
  ⟨floorRationalCodeOfRat q,floorRationalCodeOfRat_value q⟩

example (axis code : ℕ) :
    floorExprDecode (floorExprDiffCode axis code)=floorJetDiff (floorExprAxis axis) (floorExprDecode code) :=
  floorExprDecode_diffCode axis code

example (code : ℕ) (alpha : Fin 3 → ℕ) :
    floorExprDecode (floorExprJetCode code (alpha 0,alpha 1,alpha 2))=
      floorJetWord (floorExprDecode code) (sourceCanonicalWord alpha) :=
  floorExprDecode_jetCode code alpha

-- Direct finite-program controls, separate from the universal Code.eval proofs.
#eval floorRationalCodeValue
  (floorExprRawApprox (floorExprEncode (.integer (-3)))
    (.zero,(floorRationalCodeNat 0,floorRationalCodeNat 1,floorRationalCodeNat 2),floorRationalCodeNat 1)) == -3
#eval floorRationalCodeValue
  (floorExprRawApprox (floorExprNode 1 5)
    (.zero,(floorRationalCodeNat 0,floorRationalCodeNat 1,floorRationalCodeNat 2),floorRationalCodeNat 1)) == 2
#eval floorRationalCodeValue
  (floorExprRawApprox (floorExprNode 9 8)
    (.zero,(floorRationalCodeNat 0,floorRationalCodeNat 1,floorRationalCodeNat 2),floorRationalCodeNat 1)) == 0
#eval floorRationalCodeValue
  (floorExprRawApprox (floorExprNode 3 2)
    (.zero,(floorRationalCodeNat 4,floorRationalCodeNat 3,floorRationalCodeNat 3),floorRationalCodeNat 1)) == 0
#eval floorRationalCodeValue
  (floorEncodedJetSource .zero
    ((floorRationalCodeNat 0,floorRationalCodeNat 0,floorRationalCodeNat 0),(0,0,0),0,0)) == 1

set_option autoImplicit false
open Set Metric MeasureTheory
open scoped ContDiff Quaternion


-- Literal original all-multiindex program promises and physical ball/gap
-- produce the same saved artifact for H1 approximation and source-free
-- point decoding. Decoder precision is distinct from producer precision.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ x, ‖v x‖=1) (hp : IsPeriodicField v)
    (program : RationalJetSource)
    (hprogram : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ physicalPeriod) → ∀ j,
      |(program ((a,alpha),b) j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (rationalSpatialPoint a) j| ≤ (2^b : ℝ)⁻¹)
    (bounds : ℕ → ℚ) (hbounds : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x → ‖spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ))
    (center : SpatialPoint) (radius : ℝ)
    (hball : ∀ x∈Metric.closedBall center radius, InFundamentalCube x)
    (gap : ℚ) (hgap : 0<gap)
    (hseparation : ∀ x∈Metric.closedBall center radius, ∀ y, OnCubeBoundary y → (gap : ℝ) ≤ ‖x-y‖)
    (hconstant : ∀ x y, InFundamentalCube x → InFundamentalCube y →
      x∉Metric.closedBall center radius → y∉Metric.closedBall center radius → v x=v y)
    (tolerance : ℚ) (ht : 0<tolerance) :
    ∃ prepared artifact, cachedMeanPreparationRun program bounds=some prepared ∧
      automaticStoredGaugeArtifactFromGap program bounds gap tolerance=some artifact ∧
      ContDiff ℝ ∞ (gaugeFourierArtifactField artifact) ∧
      IsPeriodicField (gaugeFourierArtifactField artifact) ∧
      let eta := referenceUnitCollar gap
      let collar := referenceUnitCollar_spec gap hgap
      let margin : 7*(eta : ℝ) ≤ (gap : ℝ)/2 := by
        have h : ((7*eta : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
        simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
      let q := preparedPeriodicReference v hv hu program hprogram prepared eta
      let spec := sourcePeriodicReference_spec v hv hu hp (originalFirstJetPair program 0)
        (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v program (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v program hprogram))
        (prepared.derivativeBounds 1) (prepared.derivativeBounds 2)
        eta collar.1 (Metric.closedBall center radius) hball (gap : ℝ) (Rat.cast_pos.mpr hgap)
        hseparation hconstant margin
      let Q := selectedPoissonGauge q spec.2.1.1 spec.1 prepared.sector
      let error := fun X => Q X-gaugeFourierArtifactField artifact X
      Real.sqrt ((∫ X : SpatialPoint in {x | InFundamentalCube x}, ‖error X‖^2)+
        ∑ i : Fin 3, ∫ X : SpatialPoint in {x | InFundamentalCube x}, ‖spatialWordPartial error [i] X‖^2) ≤
          (tolerance : ℝ)/2 ∧
      ∀ X : Fin 3 → ℚ, ∀ accuracy : ℚ, 0<accuracy →
        ‖rationalQuaternionCast (gaugeFourierArtifactValue artifact X accuracy)-
          gaugeFourierArtifactField artifact (rationalSpatialPoint X)‖ ≤ (accuracy : ℝ)/2 := by
  obtain ⟨prepared,artifact,hrun,hauto,hcert⟩ := automaticStoredGaugeArtifactFromGap_H1_correct
    v hv hu hp program hprogram bounds hbounds gap hgap (Metric.closedBall center radius)
    hball hseparation hconstant tolerance ht
  refine ⟨prepared,artifact,hrun,hauto,gaugeFourierArtifactField_contDiff artifact,
    gaugeFourierArtifactField_periodic artifact,?_⟩
  dsimp only at hcert ⊢
  refine ⟨?_,hcert.2.2⟩
  simpa only [physicalFieldH1Energy,physicalCubeIntegral_eq_volume] using hcert.2.1



-- Actual saved preparation data supplies all later grid and point requests.
example (program : RationalJetSource) (prepared : CachedMeanPreparation) (gap : ℚ)
    (address : Fin 3 → ℚ) (accuracy : ℚ) :
    storedConnectionSampling program (storeReferenceFrame program prepared (referenceUnitCollar gap)) address accuracy=
      sourceConnectionSampling program prepared (referenceUnitCollar gap) address accuracy :=
  storedConnectionSampling_store program prepared _ address accuracy

example (program : RationalJetSource) (bounds : ℕ → ℚ) (gap eps : ℚ)
    (frame : StoredReferenceFrame) (result : PoissonCoefficientPreparation)
    (h : storedAutomaticPoissonCoefficientsFromGap program bounds gap eps=some (frame,result)) :
    ∃ prepared, cachedMeanPreparationRun program bounds=some prepared ∧
      frame=storeReferenceFrame program prepared (referenceUnitCollar gap) ∧
      result.prepared=frame.prepared ∧ result.referenceCache=frame.regularity :=
  storedAutomaticPoissonCoefficientsFromGap_frame program bounds gap eps frame result h

private def frameControlPreparation : CachedMeanPreparation :=
  ⟨(fun r => if r=0 then 1 else 0),[1],⟨(fun _ => ⟨0,0⟩),(fun _ => ⟨-1/2,0,1/2⟩)⟩⟩

private def frameControlSource (sign : ℚ) : RationalJetSource :=
  fun query j => if query.1.2 0=0 ∧ query.1.2 1=0 ∧ query.1.2 2=0 then
    (if j=0 then sign else 0) else 0

#eval (storeReferenceFrame (frameControlSource 1) frameControlPreparation (1/16)).chart == SeedChart.north
#eval (storeReferenceFrame (frameControlSource (-1)) frameControlPreparation (1/16)).chart == SeedChart.south
private def frameControlQuaternionEqual (value : Option (Quaternion ℚ)) (expected : Quaternion ℚ) : Bool :=
  match value with
  | none => false
  | some q => q.re==expected.re && q.imI==expected.imI && q.imJ==expected.imJ && q.imK==expected.imK

#eval frameControlQuaternionEqual
  (storedReferenceValue (frameControlSource 1)
    (storeReferenceFrame (frameControlSource 1) frameControlPreparation (1/16)) ![1,1,1] 1)
  (⟨1,0,0,0⟩ : Quaternion ℚ)
#eval frameControlQuaternionEqual
  (storedReferenceValue (frameControlSource (-1))
    (storeReferenceFrame (frameControlSource (-1)) frameControlPreparation (1/16)) ![0,0,0] 1)
  (⟨0,0,1,0⟩ : Quaternion ℚ)

private def frameControlPositivePreparation : CachedMeanPreparation :=
  ⟨(fun r => if r=0 ∨ r=1 then 1 else 0),[1,2,3,4,5,6,7,8,9],frameControlPreparation.sector⟩

-- Positive m1 follows the boundary branch and still uses the saved chart.
#eval frameControlQuaternionEqual
  (storedReferenceValue (frameControlSource 1)
    (storeReferenceFrame (frameControlSource 1) frameControlPositivePreparation (1/16)) ![1,1,1] 1)
  (⟨1,0,0,0⟩ : Quaternion ℚ)

#eval frameControlQuaternionEqual
  (let frame := storeReferenceFrame (frameControlSource 1) frameControlPreparation (1/16)
   referenceValueWithSeeds (frameControlSource 1) frame
     (storeReferenceSeedPalette (frameControlSource 1) frame 1) ![1,1,1])
  (⟨1,0,0,0⟩ : Quaternion ℚ)

private def frameControlSmallPositivePreparation : CachedMeanPreparation :=
  ⟨(fun r => if r=0 then 1 else if r=1 then 1/256 else 0),[1,2,3,4,5,6,7,8,9],
    frameControlPreparation.sector⟩

-- A genuinely executed nonzero-m1 transition branch: both phase-log
-- terminal seeds are read from the palette, and the constant field stays 1.
#eval frameControlQuaternionEqual
  (let frame := storeReferenceFrame (frameControlSource 1) frameControlSmallPositivePreparation (1/16)
   referenceValueWithSeeds (frameControlSource 1) frame
     (storeReferenceSeedPalette (frameControlSource 1) frame 1) ![125/128,1/2,1/2])
  (⟨1,0,0,0⟩ : Quaternion ℚ)


-- Fees may depend on every actual query. The numerical palette and request
-- ledger are projections of the same execution; this is a source-fee bound.
example (source : ChargedOriginalJetSource) (frame : StoredReferenceFrame)
    (tolerance : ℚ) (T : ℕ)
    (hT : ∀ query∈referenceSeedRequests frame tolerance, (source query).2 ≤ T) :
    let execution := referenceSeedPaletteExecution source frame tolerance
    execution.palette=sourceSeedPalette (fun query => (source query).1) frame tolerance ∧
    execution.requests.length=8 ∧ execution.sourceCharge ≤ 8*T := by
  dsimp only
  refine ⟨?_,?_,referenceSeedPaletteExecution_charge_le source frame tolerance T hT⟩
  · rw [referenceSeedPaletteExecution_value,sourceSeedPalette_correct]
  · rw [referenceSeedPaletteExecution_requests,referenceSeedRequests_length]

example (source : ChargedOriginalJetSource) (frame : StoredReferenceFrame)
    (M : ℕ) (tolerance : ℚ) :
    let gamma := connectionSampleAccuracy frame.regularity.corrected.correctedBounds[1]
      frame.regularity.corrected.correctedBounds[2] tolerance
    let execution := referenceSeedPaletteExecution source frame gamma
    connectionGridWithSeeds (fun query => (source query).1) frame M tolerance=
      connectionGridExecution
        (fun index => connectionSampleWithSeeds (fun query => (source query).1) frame execution.palette
          (sourceMeanUnitPoint M index) tolerance) (sourceMeanGrid M) := by
  dsimp only
  rw [referenceSeedPaletteExecution_value]
  simp only [connectionGridWithSeeds,sourceSeedPalette_correct]

#eval (let frame := storeReferenceFrame (frameControlSource 1) frameControlPreparation (1/16)
       let execution := referenceSeedPaletteExecution (fun query => (frameControlSource 1 query,3)) frame 1
       execution.requests.length==8 && execution.sourceCharge==24)

set_option autoImplicit false
open scoped Quaternion ContDiff


-- Literal original all-multiindex Cauchy promises; numerical code receives
-- neither the true spin nor any exact seed or real argument oracle.
example (v : SpatialPoint → SpatialPoint) (hu : ∀ X, ‖v X‖=1)
    (program : RationalJetSource)
    (hprogram : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ physicalPeriod) → ∀ j,
      |(program ((a,alpha),b) j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (rationalSpatialPoint a) j| ≤ (2^b : ℝ)⁻¹)
    (m1 m2 : ℚ) (fromChart toChart : SeedChart)
    (hfrom : originalSeedChartAccepted program m1 m2 fromChart=true)
    (hto : originalSeedChartAccepted program m1 m2 toChart=true)
    (accuracy : ℚ) (ha : 0<accuracy) :
    ∃ result, originalSeedTransitionRun program m1 m2 fromChart toChart accuracy=some result ∧
      ‖rationalQuaternionCast result-
        exactChartSeed toChart (sourceQuaternion v 0)*star (exactChartSeed fromChart (sourceQuaternion v 0))‖ ≤
          (accuracy : ℝ)/2 :=
  originalSeedTransitionRun_correct v hu program hprogram m1 m2 fromChart toChart hfrom hto accuracy ha

example (saved : TransferredGaugeArtifact) (X : Fin 3 → ℚ) (a : ℚ) (ha : 0<a) :
    ‖rationalQuaternionCast (transferredGaugeArtifactValue saved X a)-
      rationalQuaternionCast saved.transition*gaugeFourierArtifactField saved.base (rationalSpatialPoint X)‖ ≤
        (a : ℝ)/2 := transferredGaugeArtifactValue_error saved X a ha

example (A C : ℍ) (F Q : QuaternionField) (hF : ContDiff ℝ ∞ F) (hQ : ContDiff ℝ ∞ Q) :
    physicalFieldH1Energy (fun X => A*F X-C*Q X) ≤
      2*‖A‖^2*physicalFieldH1Energy (fun X => F X-Q X)+
      2*‖A-C‖^2*physicalFieldH1Energy Q := physicalFieldH1Energy_transfer_error A C F Q hF hQ

#eval !(seedChartAccepted ![-7/16,0,0] .north) && seedChartAccepted ![-7/16,0,0] .south
#eval seedChartAccepted ![7/16,0,0] .north && !(seedChartAccepted ![7/16,0,0] .south)
#eval seedChartAccepted ![0,0,0] .north && seedChartAccepted ![0,0,0] .south

private def atlasControlSource : RationalJetSource := fun query j =>
  if query.1.2 0=0 ∧ query.1.2 1=0 ∧ query.1.2 2=0 then ![-7/25,24/25,0] j else 0

private def atlasQuaternionClose (result : Option (Quaternion ℚ)) (q : Quaternion ℚ) (t : ℚ) : Bool :=
  match result with
  | none => false
  | some value => |value.re-q.re|+|value.imI-q.imI|+|value.imJ-q.imJ|+|value.imK-q.imK| ≤ t

#eval atlasQuaternionClose (originalSeedTransitionRun atlasControlSource 0 0 .north .south (1/64))
  (⟨0,1,0,0⟩ : Quaternion ℚ) (1/64)
#eval atlasQuaternionClose (originalSeedTransitionRun atlasControlSource 0 0 .south .north (1/64))
  (⟨0,-1,0,0⟩ : Quaternion ℚ) (1/64)
#eval (match originalSeedTransitionRun atlasControlSource 0 0 .north .north (1/64) with
       | none => false
       | some q => q.imI==0 && q.imJ==0 && q.imK==0 && q.re != 1)

private def atlasControlArtifact : TransferredGaugeArtifact :=
  ⟨⟨[(Vector.ofFn (fun _ : Fin 3 => (0 : ℤ)),
     Vector.ofFn (fun j : Fin 4 => if j=0 then ((1,0) : RationalCircleSample) else (0,0)))]⟩,
     (⟨0,1,0,0⟩ : Quaternion ℚ)⟩

#eval (let q := transferredGaugeArtifactValue atlasControlArtifact ![-100,12345/7,999] (1/100)
       q.re==0 && q.imI==1 && q.imJ==0 && q.imK==0)


-- Complete original-input automatic producer, same saved field and two errors.
example (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ x, ‖v x‖=1) (hp : IsPeriodicField v)
    (program : RationalJetSource)
    (hprogram : ∀ (a : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ physicalPeriod) → ∀ j,
      |(program ((a,alpha),b) j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (rationalSpatialPoint a) j| ≤ (2^b : ℝ)⁻¹)
    (bounds : ℕ → ℚ) (hbounds : ∀ alpha : Fin 3 → ℕ, 0<(∑ i : Fin 3, alpha i) → ∀ x,
      InFundamentalCube x → ‖spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) x‖ ≤
          (bounds (∑ i : Fin 3, alpha i) : ℝ))
    (center : SpatialPoint) (radius : ℝ)
    (hball : ∀ x∈Metric.closedBall center radius, InFundamentalCube x)
    (gap : ℚ) (hgap : 0<gap)
    (hseparation : ∀ x∈Metric.closedBall center radius, ∀ y, OnCubeBoundary y → (gap : ℝ) ≤ ‖x-y‖)
    (hconstant : ∀ x y, InFundamentalCube x → InFundamentalCube y →
      x∉Metric.closedBall center radius → y∉Metric.closedBall center radius → v x=v y)
    (toChart : SeedChart)
    (hto : ∀ prepared, cachedMeanPreparationRun program bounds=some prepared →
      originalSeedChartAccepted program (prepared.derivativeBounds 1) (prepared.derivativeBounds 2) toChart=true)
    (tolerance : ℚ) (ht : 0<tolerance) :
    ∃ prepared artifact, cachedMeanPreparationRun program bounds=some prepared ∧
      automaticSeedTransferredArtifact program bounds gap toChart tolerance=some artifact ∧
      ContDiff ℝ ∞ (transferredGaugeArtifactField artifact) ∧
      IsPeriodicField (transferredGaugeArtifactField artifact) ∧
      let eta := referenceUnitCollar gap
      let collar := referenceUnitCollar_spec gap hgap
      let margin : 7*(eta : ℝ) ≤ (gap : ℝ)/2 := by
        have h : ((7*eta : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
        simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
      let q := preparedPeriodicReference v hv hu program hprogram prepared eta
      let spec := sourcePeriodicReference_spec v hv hu hp (originalFirstJetPair program 0)
        (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalFirstJetAccurate.legacy v program (Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalAllJetAccurate.first v program hprogram))
        (prepared.derivativeBounds 1) (prepared.derivativeBounds 2)
        eta collar.1 (Metric.closedBall center radius) hball (gap : ℝ) (Rat.cast_pos.mpr hgap)
        hseparation hconstant margin
      let Q := selectedPoissonGauge q spec.2.1.1 spec.1 prepared.sector
      let C := seedChartTransition (storeReferenceFrame program prepared eta).chart toChart (sourceQuaternion v 0)
      let target := constantLeftGauge C Q
      (∀ X, ‖target X‖=1 ∧ hopf (target X)=sourceQuaternion v X) ∧
      IsSolenoidal target ∧ (∀ X j, connection target X j=connection Q X j) ∧
      HasSeedChartPhase toChart (target 0) ∧
      let error := fun X => target X-transferredGaugeArtifactField artifact X
      Real.sqrt ((∫ X : SpatialPoint in {x | InFundamentalCube x}, ‖error X‖^2)+
        ∑ i : Fin 3, ∫ X : SpatialPoint in {x | InFundamentalCube x}, ‖spatialWordPartial error [i] X‖^2) ≤
          (tolerance : ℝ)/2 ∧
      ∀ X : Fin 3 → ℚ, ∀ accuracy : ℚ, 0<accuracy →
        ‖rationalQuaternionCast (transferredGaugeArtifactValue artifact X accuracy)-
          transferredGaugeArtifactField artifact (rationalSpatialPoint X)‖ ≤ (accuracy : ℝ)/2 := by
  obtain ⟨prepared,artifact,hrun,hauto,hcert⟩ := automaticSeedTransferredArtifact_H1_correct
    v hv hu hp program hprogram bounds hbounds gap hgap (Metric.closedBall center radius)
    hball hseparation hconstant toChart hto tolerance ht
  refine ⟨prepared,artifact,hrun,hauto,transferredGaugeArtifactField_contDiff artifact,
    transferredGaugeArtifactField_periodic artifact,?_⟩
  have htarget := seedTransferredTarget_spec v hv hu hp program hprogram prepared gap hgap
    (Metric.closedBall center radius) hball hseparation hconstant toChart (hto prepared hrun)
  dsimp only at hcert htarget ⊢
  refine ⟨htarget.2.1,htarget.2.2.2.1,htarget.2.2.2.2.1,htarget.2.2.2.2.2.2,?_,hcert.2.2⟩
  simpa only [physicalFieldH1Energy,physicalCubeIntegral_eq_volume] using hcert.2.1



example (a b : SeedChart) :
    ContDiffOn ℝ ∞ (seedChartTransition a b)
      {s : ℍ | (match a with | .north => -(1/2 : ℝ)<s.imI | .south => s.imI<(1/2 : ℝ)) ∧
        (match b with | .north => -(1/2 : ℝ)<s.imI | .south => s.imI<(1/2 : ℝ))} :=
  seedChartTransition_contDiffOn a b

example (chart : SeedChart) : IsOpen (seedChartDomain chart) := isOpen_seedChartDomain chart


set_option autoImplicit false

open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine
open Qatlib.Concepts.BitWordCompiler

-- The fixed binary machine quantifier precedes every arbitrary raw operand.
-- Both clock and visited-space bounds concern the same encoded return value.
example : ∃ (states coef : ℕ) (machine : Turing.TM0.Machine CanonicalCodec.TM.Symbol (Fin (states+1))),
    0<coef ∧ ∀ (p n r s : ℕ) (_hd : r≠s),
      ∃ result : RedundantRational.Frac,
        CanonicalCodec.Runs machine (PaidFractionInverse.input p n r s) (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode result)
          (coef*(1+(PaidFractionInverse.input p n r s).length)^2)
          (coef*(1+(PaidFractionInverse.input p n r s).length)^2) ∧
        RedundantRational.value result=(((p : ℚ)-n)/((r : ℚ)-s))⁻¹ := by
  obtain ⟨states,coef,machine,hcoef,hrun⟩ := Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.inverse_machine
  refine ⟨states,coef,machine,hcoef,?_⟩
  intro p n r s hd
  let input : RedundantRational.Frac := ⟨(p,n),(r,s),hd⟩
  refine ⟨RedundantRational.inv input,(hrun input).1,?_⟩
  exact (hrun input).2

example (q : FloorRationalCode) :
    RedundantRational.value (RedundantRational.inv (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.ofFloorCode q))=(floorRationalCodeValue q)⁻¹ := by
  rw [RedundantRational.value_inv,Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.ofFloorCode_value]

#eval (RedundantRational.value (RedundantRational.inv (⟨(123,123),(17,3),by decide⟩ : RedundantRational.Frac))==0)
#eval (RedundantRational.value (RedundantRational.inv (⟨(7,1),(0,3),by decide⟩ : RedundantRational.Frac))==(-1/2 : ℚ))
#eval (RedundantRational.value (RedundantRational.inv (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.ofFloorCode ((2^400+1,2^400),6)))==7)


example : ∃ (states coef : ℕ) (machine : Turing.TM0.Machine CanonicalCodec.TM.Symbol (Fin (states+1))),
    0<coef ∧ ∀ q : RedundantRational.Frac, ∃ answer : RedundantRational.Frac,
      CanonicalCodec.Runs machine (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q) (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode answer)
        (coef*(1+(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q).length)^2)
        (coef*(1+(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q).length)^2) ∧
      Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.read (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode answer)=some (answer,[]) ∧
      RedundantRational.value answer=(RedundantRational.value q)⁻¹ := by
  obtain ⟨states,coef,machine,hcoef,hrun⟩ := Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.inverse_machine
  refine ⟨states,coef,machine,hcoef,?_⟩
  intro q
  refine ⟨RedundantRational.inv q,(hrun q).1,?_,(hrun q).2⟩
  simpa only [List.append_nil] using Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.read_complete (RedundantRational.inv q) []

example (X : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ) :
    ∃ query : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.Query, Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.queryValue query=((X,alpha),b) ∧
      ∀ tail, Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.readQuery (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.encodeQuery query++tail)=some (query,tail) :=
  Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.original_query_coverage X alpha b

example (reply : Fin 3 → ℚ) : ∃ payload : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.Reply,
    Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.replyValue payload=reply ∧ ∀ tail,
      Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.readReply (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.encodeReply payload++tail)=some (payload,tail) :=
  Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.original_reply_coverage reply

#eval (match Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.read
          (CanonicalCodec.natBits 1++(CanonicalCodec.natBits 0++
            (CanonicalCodec.natBits 2++CanonicalCodec.natBits 2))) with
       | none => true
       | some _ => false)

#eval (let query := Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.queryOfOriginal ((![-19/23,(2^200 : ℚ)/7,3/5],![0,0,9]),400)
       match Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.readQuery (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.encodeQuery query++[false,true]) with
       | none => false
       | some (q,tail) => q.precision==400 && q.alpha[2]==9 &&
           RedundantRational.value q.point[0]==(-19/23 : ℚ) &&
           RedundantRational.value q.point[1]==(2^200 : ℚ)/7 && tail==[false,true])


-- Source accuracy is the original input promise for an actual finite
-- machine, not a promise about the positive gauge algorithm's conclusion.
example (v : SpatialPoint → SpatialPoint) {states : ℕ}
    (machine : Turing.TM0.Machine CanonicalCodec.TM.Symbol (Fin (states+1)))
    (hs : ∀ (X : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ),
      (∀ i, 0 ≤ (X i : ℝ) ∧ (X i : ℝ) ≤ physicalPeriod) →
      ∃ (reply : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.Reply) (time space : ℕ),
        CanonicalCodec.Runs machine (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.encodeQuery (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.queryOfOriginal ((X,alpha),b)))
          (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.encodeReply reply) time space ∧
        ∀ j, |(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.replyValue reply j : ℝ)-spatialWordPartial v
          (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
          (rationalSpatialPoint X) j| ≤ (2^b : ℝ)⁻¹)
    (X : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ)
    (hX : ∀ i, 0 ≤ (X i : ℝ) ∧ (X i : ℝ) ≤ physicalPeriod) :
    ∃ (reply : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.Reply) (time space steps : ℕ),
      CanonicalCodec.Runs machine (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.encodeQuery (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.queryOfOriginal ((X,alpha),b)))
        (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.encodeReply reply) time space ∧
      CanonicalCodec.TM.Stacks.stackRun
          (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program machine)
          steps (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial
            (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.encodeQuery (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.queryOfOriginal ((X,alpha),b))))=
        some ⟨none,default,Function.update (fun _ => [])
          Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot
          (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.encodeReply reply).reverse⟩ ∧
      CanonicalCodec.TM.Stacks.stackRunClock
          (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program machine)
          steps (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial
            (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.encodeQuery (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.queryOfOriginal ((X,alpha),b)))) ≤
        10050*(1+(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.encodeQuery (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.queryOfOriginal ((X,alpha),b))).length+time)^2 ∧
      Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.readReply (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.encodeReply reply)=some (reply,[]) ∧
      ∀ j, |(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.replyValue reply j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (rationalSpatialPoint X) j| ≤ (2^b : ℝ)⁻¹ :=
  Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.source_call_accurate v machine hs X alpha b hX


example (v : SpatialPoint → SpatialPoint) {states : ℕ}
    (machine : Turing.TM0.Machine CanonicalCodec.TM.Symbol (Fin (states+1)))
    (hb : ∀ order : ℕ, 0<order → ∃ (answer : RedundantRational.Frac) (time space : ℕ),
      CanonicalCodec.Runs machine (CanonicalCodec.natBits order) (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode answer) time space ∧
      ∀ alpha : Fin 3 → ℕ, (∑ i, alpha i)=order → ∀ X : SpatialPoint, InFundamentalCube X →
        ‖spatialWordPartial v (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) X‖ ≤
          (RedundantRational.value answer : ℝ)) (order : ℕ) (ho : 0<order) :
    ∃ (answer : RedundantRational.Frac) (time space steps : ℕ),
      CanonicalCodec.Runs machine (CanonicalCodec.natBits order) (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode answer) time space ∧
      CanonicalCodec.TM.Stacks.stackRun
          (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program machine)
          steps (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial
            (CanonicalCodec.natBits order))=
        some ⟨none,default,Function.update (fun _ => [])
          Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot
          (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode answer).reverse⟩ ∧
      CanonicalCodec.TM.Stacks.stackRunClock
          (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program machine)
          steps (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial
            (CanonicalCodec.natBits order)) ≤ 10050*(1+(CanonicalCodec.natBits order).length+time)^2 ∧
      Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.read (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode answer)=some (answer,[]) ∧
      ∀ alpha : Fin 3 → ℕ, (∑ i, alpha i)=order → ∀ X : SpatialPoint, InFundamentalCube X →
        ‖spatialWordPartial v (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) X‖ ≤
          (RedundantRational.value answer : ℝ) :=
  Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundProtocol.source_call_accurate v machine hb order ho

-- The same fixed compiled machine returns all nine original bound answers.
-- This is a fixed nine-call subroutine, not the cached zero shortcut.
example (v : SpatialPoint → SpatialPoint) {states : ℕ}
    (M : Turing.TM0.Machine CanonicalCodec.TM.Symbol (Fin (states+1)))
    (h : ∀ order : ℕ, 0<order → ∃ (answer : RedundantRational.Frac) (t s : ℕ),
      CanonicalCodec.Runs M (CanonicalCodec.natBits order) (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode answer) t s ∧
      ∀ alpha : Fin 3 → ℕ, (∑ i,alpha i)=order → ∀ X : SpatialPoint, InFundamentalCube X →
        ‖spatialWordPartial v (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) X‖ ≤
          (RedundantRational.value answer : ℝ)) :
    ∃ (q : ℕ) (N : Turing.TM0.Machine CanonicalCodec.TM.Symbol (Fin (q+1))) (c : ℕ), 0<c ∧
      ∃ (answers : Fin 9 → RedundantRational.Frac) (t s : Fin 9 → ℕ),
        (∀ i,CanonicalCodec.Runs M (CanonicalCodec.natBits (i.val+1))
          (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode (answers i)) (t i) (s i)) ∧
        CanonicalCodec.Runs N [] (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBank.bankOutput (fun i => Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode (answers i)))
          (c*(1+Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBank.bankBudget (fun i => Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode (answers i)) t+
            (1+(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBank.bankOutput (fun i => Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode (answers i))).length)^2))
          (c*(1+Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBank.bankBudget (fun i => Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode (answers i)) t+
            (1+(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBank.bankOutput (fun i => Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode (answers i))).length)^2)) ∧
        (∀ tail,Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBank.readMany 9
          (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBank.bankOutput (fun i => Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode (answers i))++tail)=some (List.ofFn answers,tail)) ∧
        ∀ (i : Fin 9) (alpha : Fin 3 → ℕ), (∑ j,alpha j)=i.val+1 →
          ∀ X : SpatialPoint,InFundamentalCube X →
            ‖spatialWordPartial v (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) X‖ ≤
              (RedundantRational.value (answers i) : ℝ) :=
  Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBank.original_bounds_bank v M h

example {states : ℕ} (M : Turing.TM0.Machine CanonicalCodec.TM.Symbol (Fin (states+1))) :
    ∃ (q : ℕ) (N : Turing.TM0.Machine CanonicalCodec.TM.Symbol (Fin (q+1))) (c : ℕ), 0<c ∧
      ∀ (answers : Fin 9 → CanonicalCodec.Bits) (t s : Fin 9 → ℕ) (B : ℕ),
        (∀ i,CanonicalCodec.Runs M (CanonicalCodec.natBits (i.val+1)) (answers i) (t i) (s i)) →
        (∀ i,(answers i).length≤B) → (∀ i,t i≤B) →
        CanonicalCodec.Runs N [] (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBank.bankOutput answers) (c*(1+B)^2) (c*(1+B)^2) :=
  Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBank.bank_machine_quadratic M

-- Large, unreduced fields exercise the whole bank codec with a residual tail.
private def paidBoundSamples (i : Fin 9) : RedundantRational.Frac :=
  ⟨(2^400+i.val,2^400),(i.val+1,0),by omega⟩
#eval (match Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBank.readMany 9
    (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBank.bankOutput (fun i => Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode (paidBoundSamples i))++[true,false,true]) with
  | some (answers,tail) => answers.map RedundantRational.value==
      (List.ofFn paidBoundSamples).map RedundantRational.value && tail==[true,false,true]
  | none => false)
#eval ((Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBank.nextSource (states := 0) 8==.emit 0 0) &&
  (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBank.nextEmit (states := 0) 8==.done) &&
  (List.ofFn (fun i : Fin 9 => i.val+1)==[1,2,3,4,5,6,7,8,9]))
#eval (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBank.readMany 9
  (CanonicalCodec.natBits 0++CanonicalCodec.natBits 0++CanonicalCodec.natBits 4++CanonicalCodec.natBits 4)==none)


set_option autoImplicit false
set_option exponentiation.threshold 512
open Turing

open Qatlib.Concepts.BitWordCompiler
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine

example : ∃ (states c : ℕ) (M : TM0.Machine CanonicalCodec.TM.Symbol (Fin (states+1))), 0<c ∧
    ∀ (p n r s : ℕ) (_hd : r≠s),
      CanonicalCodec.Runs M (PaidFractionInverse.input p n r s) [decide (p=n)]
        (c*(1+(PaidFractionInverse.input p n r s).length)^2)
        (c*(1+(PaidFractionInverse.input p n r s).length)^2) := by
  obtain ⟨states,c,M,hc,hrun⟩ := Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.raw_machine
  exact ⟨states,c,M,hc,fun p n r s hd => hrun ⟨(p,n),(r,s),hd⟩⟩

example : ∃ (states c : ℕ) (M : TM0.Machine CanonicalCodec.TM.Symbol (Fin (states+1))), 0<c ∧
    ∀ (v : SpatialPoint → SpatialPoint) (order : ℕ) (q : RedundantRational.Frac),
      (∀ alpha : Fin 3 → ℕ,(∑ i,alpha i)=order → ∀ X : SpatialPoint,InFundamentalCube X →
        ‖spatialWordPartial v (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) X‖ ≤
          (RedundantRational.value q : ℝ)) →
      CanonicalCodec.Runs M (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q)
        [decide (sourceMeanCompressedBound (RedundantRational.value q)=0)]
        (c*(1+(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q).length)^2)
        (c*(1+(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q).length)^2) :=
  Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.original_bound_zero_machine

example (q : RedundantRational.Frac) : ∃ ticks,
    CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.program ticks
      (TM2.init Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.rawSlot (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q).reverse)=
        some ⟨none,default,Function.update (fun _ => []) Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.outputSlot [decide (q.num.1=q.num.2)]⟩ ∧
    CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.program ticks
      (TM2.init Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.rawSlot (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q).reverse)≤
        11000*(1+(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q).length)^2 := Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.source_exec q

#eval Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.twoZeroBits (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode (RedundantRational.inv
  (⟨(2^400,2^400),(0,17),by decide⟩ : RedundantRational.Frac)))
#eval !(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.twoZeroBits (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode (RedundantRational.inv
  (⟨(1,0),(2^400,0),by decide⟩ : RedundantRational.Frac))))
#eval !(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.twoZeroBits (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode (RedundantRational.inv
  (⟨(0,9),(0,3),by decide⟩ : RedundantRational.Frac))))
#eval (sourceMeanCompressedBound (1/(2^400 : ℚ))>0)

-- Execute the actual finite program on small words, including its cleanup.
private def zeroNativeRun : ℕ → Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.Config → Option Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.Config
  | 0,_ => none
  | fuel+1,cfg => match cfg.l with
    | none => some cfg
    | some _ => (TM2.step Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.program cfg).bind (zeroNativeRun fuel)

private def zeroNativeCheck (p n r s : ℕ) (flag : Bool) : Bool :=
  match zeroNativeRun 10000 (TM2.init Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.rawSlot (PaidFractionInverse.input p n r s).reverse) with
  | none => false
  | some last => (last.stk Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.outputSlot==[flag]) &&
      decide (∀ slot : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.Slot,slot≠Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.outputSlot → last.stk slot=[]) &&
      decide (last.var=default)

#eval zeroNativeCheck 5 5 3 1 true
#eval zeroNativeCheck 0 9 0 3 false

-- Both the exact original bytes and the physically generated flag survive.
example (q : RedundantRational.Frac) : ∃ ticks,
    CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.program ticks
      ⟨some (.copy .emit),default,Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.state (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q) (fun _ => [])⟩=
      some ⟨none,default,Function.update
        (Function.update (fun _ => []) Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.savedSlot (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q))
        Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.outputSlot [decide (q.num.1=q.num.2)]⟩ ∧
    CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.program ticks
      ⟨some (.copy .emit),default,Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.state (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q) (fun _ => [])⟩≤
        11026*(1+(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q).length)^2 := by
  have h0 : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.state (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q) (fun _ => [])=
      Function.update (fun _ => []) Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.savedSlot (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q) := by
    funext k
    cases k with
    | inl k => rfl
    | inr k => fin_cases k <;> rfl
  have hf : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.state (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q)
        (Function.update (fun _ => []) Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.outputSlot [decide (q.num.1=q.num.2)])=
      Function.update (Function.update (fun _ => []) Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.savedSlot (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q))
        Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.outputSlot [decide (q.num.1=q.num.2)] := by
    dsimp only [Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.state]
    rw [CanonicalCodec.TM.StackCall.leftFrame_update]
    rw [show CanonicalCodec.TM.StackCall.leftFrame
      (CanonicalCodec.TM.Stacks.stackPair (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q) []) (fun _ => [])=
        Function.update (fun _ => []) Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.savedSlot (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q) from h0]
  obtain ⟨ticks,hr,hc⟩ := Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.retained_zero_execution q
  exact ⟨ticks,by simpa only [hf] using hr,hc⟩

private def retainedNativeRun : ℕ → Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.Config → Option Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.Config
  | 0,_ => none
  | fuel+1,cfg => match cfg.l with
    | none => some cfg
    | some _ => (TM2.step Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.program cfg).bind (retainedNativeRun fuel)

private def retainedNativeCheck (p n r s : ℕ) (flag : Bool) : Bool :=
  let bits := PaidFractionInverse.input p n r s
  match retainedNativeRun 10000
      ⟨some (.copy .emit),default,Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.state bits (fun _ => [])⟩ with
  | none => false
  | some last => (last.stk Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.savedSlot==bits) &&
      (last.stk Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.outputSlot==[flag]) &&
      decide (∀ slot : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.Slot,
        slot≠Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.savedSlot → slot≠Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention.outputSlot → last.stk slot=[]) &&
      decide (last.var.1=(default : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.Local)) && (last.var.2==none)

#eval retainedNativeCheck 5 5 3 1 true
#eval retainedNativeCheck 0 9 0 3 false

-- No high-order halting witness is needed when the actual first answer is zero.
example {states : ℕ} (source : TM0.Machine CanonicalCodec.TM.Symbol (Fin (states+1))) :
    ∃ (q c : ℕ) (N : TM0.Machine CanonicalCodec.TM.Symbol (Fin (q+1))),0<c ∧
      ∀ (answer : RedundantRational.Frac) (t s B : ℕ),answer.num.1=answer.num.2 →
        CanonicalCodec.Runs source (CanonicalCodec.natBits 1) (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode answer) t s →
        (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode answer).length≤B → t≤B →
        CanonicalCodec.Runs N [] (true::Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode answer) (c*(1+B)^2) (c*(1+B)^2) := by
  obtain ⟨q,N,c,hc,hrun⟩ := Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.bank_machine_quadratic source
  refine ⟨q,c,N,hc,?_⟩
  intro answer t s B hz hsource hlen htime
  have hh := hrun (fun _ => answer) (fun _ => t) (fun _ => s) B
  dsimp only at hh
  simp only [hz,decide_true,ite_true] at hh
  have hactive : ∀ i : Fin 9,i.val≤0 →
      CanonicalCodec.Runs source (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBank.queryBits i) (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode answer) t s := by
    intro i hi
    have he : i=0 := Fin.ext (by omega)
    subst i
    exact hsource
  have hresult := hh hactive (fun _ _ => hlen) (fun _ _ => htime)
  simpa [Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.bankOutput,Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.activeReplies,Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBank.emitted] using hresult

-- The full original bound-machine promise, actual used runs, output and bounds.
example {states : ℕ} (M : TM0.Machine CanonicalCodec.TM.Symbol (Fin (states+1))) :
    ∃ (q : ℕ) (N : TM0.Machine CanonicalCodec.TM.Symbol (Fin (q+1))) (c : ℕ),0<c ∧
      ∀ (v : SpatialPoint → SpatialPoint),
        (∀ order : ℕ,0<order → ∃ (answer : RedundantRational.Frac) (t s : ℕ),
          CanonicalCodec.Runs M (CanonicalCodec.natBits order) (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode answer) t s ∧
          ∀ alpha : Fin 3 → ℕ,(∑ i,alpha i)=order → ∀ X : SpatialPoint,InFundamentalCube X →
            ‖spatialWordPartial v (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) X‖ ≤
              (RedundantRational.value answer : ℝ)) →
        ∃ (answers : Fin 9 → RedundantRational.Frac) (t s : Fin 9 → ℕ),
          let words := fun i => Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode (answers i)
          let flag := decide (sourceMeanCompressedBound (RedundantRational.value (answers 0))=0)
          let stop : Fin 9 := if flag then 0 else 8
          (∀ i,i.val≤stop.val → CanonicalCodec.Runs M (CanonicalCodec.natBits (i.val+1)) (words i) (t i) (s i)) ∧
          CanonicalCodec.Runs N [] (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.bankOutput words stop flag)
            (c*(1+Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.bankBudget words t flag+
              (1+(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.bankOutput words stop flag).length)^2))
            (c*(1+Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.bankBudget words t flag+
              (1+(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.bankOutput words stop flag).length)^2)) ∧
          (∀ tail,Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.readBank
            (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.bankOutput words stop flag++tail)=
              some (flag,(List.ofFn answers).take (if flag then 1 else 9),tail)) ∧
          ∀ (i : Fin 9),i.val≤stop.val → ∀ alpha : Fin 3 → ℕ,(∑ j,alpha j)=i.val+1 →
            ∀ X : SpatialPoint,InFundamentalCube X →
              ‖spatialWordPartial v (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2) X‖ ≤
                (RedundantRational.value (answers i) : ℝ) :=
  Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.original_bounds_bank M

-- Concrete finite TM0 source programs test the complete native parent.
-- The first-only source loops on orders 2..9, testing the active-only interface.
private def boundWriterOps (bits : CanonicalCodec.Bits) : List (TM0.Stmt CanonicalCodec.TM.Symbol) :=
  bits.flatMap (fun bit => [.write (some bit),.move .right])++List.replicate bits.length (.move .left)

private def boundWriter (bits : CanonicalCodec.Bits) (allOrders : Bool) :
    TM0.Machine CanonicalCodec.TM.Symbol (Fin ((boundWriterOps bits).length+3)) := fun state symbol =>
  if h0 : state.val=0 then some (⟨1,by omega⟩,.move .right) else
  if h1 : state.val=1 then
    if allOrders || symbol==some false then some (⟨2,by omega⟩,.move .left)
    else some (⟨1,by omega⟩,.write symbol)
  else if h : state.val-2<(boundWriterOps bits).length then
    some (⟨state.val+1,by omega⟩,(boundWriterOps bits)[state.val-2]) else none

private def conditionalNativeRun {states : ℕ}
    (M : TM0.Machine CanonicalCodec.TM.Symbol (Fin (states+1))) :
    ℕ → Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.Config states → ℕ → Option (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.Config states × ℕ)
  | 0,_,_ => none
  | fuel+1,cfg,calls => match cfg.l with
    | none => some (cfg,calls)
    | some label =>
      let calls := match label with | .begin _ => calls+1 | _ => calls
      (TM2.step (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.program M) cfg).bind (fun next => conditionalNativeRun M fuel next calls)

private def conditionalNativeCheck (bits : CanonicalCodec.Bits) (allOrders flag : Bool) (wantCalls : ℕ) : Bool :=
  match conditionalNativeRun (states := (boundWriterOps bits).length+2) (boundWriter bits allOrders) 20000
      (TM2.init Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.sourceRaw []) 0 with
  | none => false
  | some (last,calls) => calls==wantCalls &&
      (last.stk Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.outputSlot==(flag::(List.replicate wantCalls bits).flatten).reverse) &&
      decide (∀ slot : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.Slot,slot≠Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.outputSlot → last.stk slot=[]) &&
      decide (last.var.1=(default : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.Local)) && (last.var.2==none)

#eval conditionalNativeCheck (PaidFractionInverse.input 5 5 3 1) false true 1
#eval conditionalNativeCheck (PaidFractionInverse.input 5 4 3 1) true false 9

#eval (match Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.readBank
    (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.bankOutput (fun _ => Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode
      (⟨(2^400,2^400),(0,17),by decide⟩ : RedundantRational.Frac)) 0 true++[false,true]) with
  | some (flag,answers,tail) => flag && answers.length==1 && tail==[false,true]
  | none => false)
#eval (match Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.readBank
    (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.bankOutput (fun _ => Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode
      (⟨(0,9),(0,3),by decide⟩ : RedundantRational.Frac)) 8 false++[true,false]) with
  | some (flag,answers,tail) => !flag && answers.length==9 && tail==[true,false]
  | none => false)


-- Actual original bound fields and prepared native compression threshold.
set_option autoImplicit false
set_option exponentiation.threshold 512
open Turing

open Qatlib.Concepts.BitWordCompiler
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine

-- Restate the exact original representation and arithmetic comparison.
example (p n r s j : ℕ) (hd : r≠s) :
    let q : RedundantRational.Frac := ⟨(p,n),(r,s),hd⟩
    (256*(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.positiveDen q).num.1+j*(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.positiveDen q).den.2 ≤
      256*(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.positiveDen q).num.2+j*(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.positiveDen q).den.1) ↔
      256*((p : ℚ)-n)/((r : ℚ)-s)≤(j : ℚ) := by
  dsimp only
  simpa only [Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.enough,RedundantRational.value,RedundantRational.Pair.value,mul_div_assoc]
    using Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.enough_iff (⟨(p,n),(r,s),hd⟩ : RedundantRational.Frac) j

example (q : RedundantRational.Frac) (hm : 0≤RedundantRational.value q) (K : ℕ)
    (hK : sourceMeanCompressedBound (RedundantRational.value q)≤(K : ℚ)) :
    Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.ceilingWitness q≤256*K ∧
      (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.ceilingWitness q : ℚ)/256=sourceMeanCompressedBound (RedundantRational.value q) ∧
      ∀ j,Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.ceilingWitness q≤j ↔ Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.enough q j :=
  ⟨Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.witness_bound q hm K hK,Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.witness_packet q hm,
    Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.witness_le_iff q hm⟩

-- The full native threshold run on two prepared inputs, including cleanup.
example (q : RedundantRational.Frac) (j : ℕ) : ∃ ticks,
    CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.program ticks
      ⟨some default,default,Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.state
        (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.preparedInputs q j) (fun _ => []) [] (fun _ => [])⟩=
      some ⟨none,default,Function.update (fun _ => []) Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.Slot.output
        [decide (256*RedundantRational.value q≤(j : ℚ))]⟩ ∧
    CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.program ticks
      ⟨some default,default,Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.state
        (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.preparedInputs q j) (fun _ => []) [] (fun _ => [])⟩≤
      500000*(39+(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q).length+2*(CanonicalCodec.natBits j).length)^3 := by
  have h := Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.prepared_execution_raw_length q j
  simpa only [CanonicalCodec.TM.Stacks.Execution,Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.enoughBit,Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.enough_iff] using h

-- Independent literal input and final-bank type for actual raw parsing.
example (p n r s : ℕ) (hd : r≠s) : ∃ ticks,
    CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.program ticks
      (TM2.init Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.Slot.raw (PaidFractionInverse.input p n r s).reverse)=
      some ⟨none,default,Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.state
        (PaidFractionInverse.operands p.bits n.bits r.bits s.bits) [] [] []⟩ ∧
    CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.program ticks
      (TM2.init Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.Slot.raw (PaidFractionInverse.input p n r s).reverse)≤
      3000*(1+(PaidFractionInverse.input p n r s).length)^2 :=
  Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.raw_fields ⟨(p,n),(r,s),hd⟩

private def qCancel : RedundantRational.Frac := ⟨(2^400,2^400),(0,17),by decide⟩
private def qTiny : RedundantRational.Frac := ⟨(1,0),(2^400,0),by decide⟩
private def qNegativeDen : RedundantRational.Frac := ⟨(0,3),(0,3),by decide⟩
private def qHalf : RedundantRational.Frac := ⟨(7,5),(7,3),by decide⟩

#eval Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.enoughBit qCancel 0
#eval !(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.enoughBit qTiny 0) && Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.enoughBit qTiny 1
#eval !(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.enoughBit qNegativeDen 255) && Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.enoughBit qNegativeDen 256
#eval !(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.enoughBit qHalf 127) && Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.enoughBit qHalf 128
#eval (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.positiveDen qNegativeDen)).length==
  (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode qNegativeDen).length

-- Execute the real statement program; test fuel is not a theorem premise.
private def thresholdNativeRun : ℕ → Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.Config → Option Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.Config
  | 0,_ => none
  | fuel+1,cfg => match cfg.l with
    | none => some cfg
    | some _ => (TM2.step Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.program cfg).bind (thresholdNativeRun fuel)

private def thresholdLocalClean : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.Local → Bool
  | ((((read,x),y),((a,b,c,d),z)),((.eq,u,v),w)) =>
      !(read || a || b || c || d) && (x==none) && (y==none) && (z==none) &&
        (u==none) && (v==none) && (w==none)
  | _ => false

private def thresholdNativeCheck (q : RedundantRational.Frac) (j : ℕ) (flag : Bool) : Bool :=
  match thresholdNativeRun 500000
      ⟨some default,default,Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.state
        (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.preparedInputs q j) (fun _ => []) [] (fun _ => [])⟩ with
  | none => false
  | some last => (last.stk .output==[flag]) &&
      decide (∀ k : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.Slot,k≠.output → last.stk k=[]) &&
      thresholdLocalClean last.var

#eval thresholdNativeCheck (⟨(0,0),(1,0),by decide⟩ : RedundantRational.Frac) 0 true
#eval thresholdNativeCheck (⟨(1,0),(1,0),by decide⟩ : RedundantRational.Frac) 255 false
#eval thresholdNativeCheck (⟨(1,0),(1,0),by decide⟩ : RedundantRational.Frac) 256 true
#eval thresholdNativeCheck qNegativeDen 256 true

private def fieldsNativeRun : ℕ → Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.Config → Option Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.Config
  | 0,_ => none
  | fuel+1,cfg => match cfg.l with
    | none => some cfg
    | some _ => (TM2.step Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.program cfg).bind (fieldsNativeRun fuel)

private def fieldsNativeCheck (q : RedundantRational.Frac) : Bool :=
  match fieldsNativeRun 10000 (TM2.init Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.Slot.raw (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q).reverse) with
  | none => false
  | some last => decide (last.stk=Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.state
      (PaidFractionInverse.operands q.num.1.bits q.num.2.bits q.den.1.bits q.den.2.bits) [] [] []) &&
      decide (last.var=default)

#eval fieldsNativeCheck (⟨(0,0),(1,0),by decide⟩ : RedundantRational.Frac)
#eval fieldsNativeCheck qNegativeDen
#eval fieldsNativeCheck qHalf


-- Native raw-bound compression checkpoint; full loop proofs remain open.
set_option autoImplicit false
open Turing

open Qatlib.Concepts.BitWordCompiler
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine

private def compressionNativeRun : ℕ → PaidBoundCompression.Machine.Config → Option PaidBoundCompression.Machine.Config
  | 0,_ => none
  | fuel+1,cfg => match cfg.l with
    | none => some cfg
    | some _ => (TM2.step PaidBoundCompression.Machine.program cfg).bind (compressionNativeRun fuel)

private def compressionReadLocalClean : CanonicalCodec.TM.NatReadEmit.Local → Bool
  | ((b,x),y) => !b && (x==none) && (y==none)
private def compressionCompareLocalClean : CanonicalCodec.TM.ReadonlyCompare.Local → Bool
  | ((.eq,a,b),c) => (a==none) && (b==none) && (c==none)
  | _ => false
private def compressionThresholdLocalClean : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.Local → Bool
  | ((((read,x),y),((a,b,c,d),z)),((.eq,u,v),w)) =>
      !(read || a || b || c || d) && (x==none) && (y==none) && (z==none) &&
        (u==none) && (v==none) && (w==none)
  | _ => false
private def compressionAdditionLocalClean : CanonicalNatAddition.Local → Bool
  | (((read,x),y),(a,b,c,d),z) =>
      !(read || a || b || c || d) && (x==none) && (y==none) && (z==none)
private def compressionLocalClean (v : PaidBoundCompression.Machine.Local) : Bool :=
  compressionReadLocalClean v.fields && compressionCompareLocalClean v.compare &&
    compressionThresholdLocalClean v.threshold && compressionAdditionLocalClean v.addition &&
    compressionReadLocalClean v.counterRead && (v.io==none)

/-- Runtime controls, not termination or cost proofs. No q-dependent fuel,
orientation bit or semantic ceiling is passed to the native machine. -/
private def compressionNativeCheck (p n r s expectedJ : ℕ) : Bool :=
  match compressionNativeRun 2500000
      (TM2.init (PaidBoundCompression.Machine.Slot.fields .raw) (PaidFractionInverse.input p n r s).reverse) with
  | none => false
  | some last => (last.stk .output==(CanonicalCodec.natBits expectedJ).reverse) &&
      decide (∀ k : PaidBoundCompression.Machine.Slot,k≠.output → last.stk k=[]) &&
      compressionLocalClean last.var

#eval compressionNativeCheck 0 0 1 0 0
#eval compressionNativeCheck 1 0 256 0 1
#eval compressionNativeCheck 0 1 0 256 1
#eval compressionNativeCheck 3 0 256 0 3
#eval compressionNativeCheck 1025 1024 256 0 1
#eval compressionNativeCheck 1024 1024 0 17 0


-- Literal prefix obligations; the full counter loop is still unproved.
example (q : RedundantRational.Frac) :
    CanonicalCodec.TM.Stacks.Execution PaidBoundCompression.Machine.program
      (TM2.init (PaidBoundCompression.Machine.Slot.fields .raw) (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q).reverse)
      ⟨some (.copyDen false .emit),default,PaidBoundCompression.Machine.state
        (PaidFractionInverse.operands q.num.1.bits q.num.2.bits q.den.1.bits q.den.2.bits)
        [] (fun _ => []) (fun _ => []) [] []⟩
      (3000*(1+(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q).length)^2) := PaidBoundCompression.Machine.parse_call q

example (q : RedundantRational.Frac) :
    decide (CanonicalCodec.TM.ReadonlyCompare.order q.den.1.bits.reverse q.den.2.bits.reverse=
      CanonicalCodec.TM.BinaryCompare.Tag.lt)=decide (q.den.1<q.den.2) :=
  PaidBoundCompression.Machine.denominator_order q
