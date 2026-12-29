import AbsoluteMass
import AbsoluteScalar
import SourceRows
import Mathlib.Analysis.Complex.Exponential

/-!
# Calibrating absolute mass from the first omitted events

The starting point is a bound on each test with respect to its two
positive laws. The reference trace has no assumed lower bound. Grid zero
is the terminal grid. The index increases toward the bare mesh.
-/

namespace YMCS.Calibration

open MeasureTheory Real Finset
noncomputable section

/-- The test space, measure and densities can vary with the integration.
M is the unit from the two positive traces. U includes the local tilt.
D measures the saving in the original positive laws. -/
structure Event (I M U D : ℝ) where
  X : Type
  ms : MeasurableSpace X
  μ : @Measure X ms
  p : X → ℝ
  h : X → ℝ
  y : X → ℝ
  W : X → ℝ
  t : ℝ
  A : ℝ
  T : ℝ
  tp : 0 ≤ t
  ts : t ≤ 1/2
  price : A+t*T ≤ U
  p0 : ∀ x, 0 ≤ p x
  p1 : ∀ x, p x ≤ h x
  dom : ∀ x, W x ≤ p x * exp (A+t*y x)
  iw : letI := ms; Integrable W μ
  ip : letI := ms; Integrable p μ
  ih : letI := ms; Integrable (fun x => h x * exp (y x)) μ
  prob : letI := ms; (∫ x, p x ∂μ) ≤ exp (-D)
  moment : letI := ms; (∫ x, h x * exp (y x) ∂μ) ≤ exp T
  test : letI := ms; I / M ≤ ∫ x, W x ∂μ

theorem bound {I M U D : ℝ} (s : Event I M U D) (hd : 0 ≤ D) :
    I / M ≤ exp (U-D/2) := by
  letI := s.ms
  have h := AbsoluteMass.event s.tp (show s.t ≤ 1 by linarith [s.ts])
      s.p0 s.p1 s.dom s.iw s.ip s.ih s.prob s.moment
  exact (le_trans s.test h).trans (exp_le_exp.mpr
    (by linarith only [s.price, mul_le_mul_of_nonneg_right s.ts hd]))

open AbsoluteScalar ScalarDisk

open YMCS MeasureTheory Coefficients Counters ArrayLog
open scoped Ring Classical
attribute [local instance] ArrayLog.meas ArrayLog.borelSpace

/-- Every finite selection has its own alphabet and counter capacity.
The input is a distinct record for each selected term and the comparison
of its individual coefficient. No bound on the sum is part of this datum. -/
inductive Realizes {I : Type} (z : I → ℂ) (F : Finset I) (W : ℝ) : Prop where
  | array {ι α E K : Type} [LinearOrder ι] [Fintype ι] [Countable α]
      [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype K] [DecidableEq K]
      {d : ℕ} [Weight (K → Counter d)]
      (D : Monomials.Data ι α E (AddMonoidAlgebra ℂ (K → Counter d)))
      (T : Thermal.Mix D)
      (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r)
      (dim : Module.finrank ℝ E = 3)
      (same : ∀ x ∈ Metric.closedBall (0:E) r, D.Q x = max 1 ‖x‖)
      {A : Finset ι} {x : ι} (hx : x ∈ A)
      (key : I → (K → ℕ)) (inj : Set.InjOn key F)
      (cap : ∀ i ∈ F, ∀ j, key i j < d)
      (matchCoeff :
        let u := ∫ X, NormedSpace.exp (D.sum A X) ∂Conditioned.product μ r
        let v := ∫ X, NormedSpace.exp (D.sum (A.erase x) X) ∂Conditioned.product μ r
        ∀ i ∈ F, ‖z i‖ ≤ W * (Weight.w (record d (key i)) *
          ‖(series (u*v⁻¹ʳ - 1)).coeff (record d (key i))‖)) :
      Realizes z F W

theorem selected {I : Type} {z : I → ℂ} {F : Finset I} {W : ℝ}
    (hw : 0 ≤ W) (h : Realizes z F W) : ∑ i ∈ F, ‖z i‖ ≤ W := by
  cases h with
  | array D T μ hr dim same hx key inj cap matchCoeff =>
    have h0 := (SourceArrays.coefficients D T μ hr dim same hx (F.image key)
      (by
        intro m hm
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
        exact cap i hi)).2.2
    rw [sum_image inj] at h0
    apply le_trans (sum_le_sum matchCoeff)
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right hw h0

/-- Individual occurrences contributing to one allocated logarithm.
The weight a to the source degree is already included in z. The real
part and the fraction charged to this root are taken after selection. -/
structure Terms (a W : ℝ) (c : ℕ → ℝ) where
  I : Type
  z : I → ℂ
  degree : I → ℕ
  fraction : I → ℝ
  pos : ∀ i, 0 ≤ fraction i
  upper : ∀ i, fraction i ≤ 1
  nonneg : 0 ≤ W
  arrays : ∀ F : Finset I, Realizes z F W
  coefficient : ∀ n, c n * a^n = ∑' i : ↥(degree ⁻¹' {n}), fraction i * (z i).re

theorem grouping {a W : ℝ} {c : ℕ → ℝ} (ha : 0 < a) (t : Terms a W c) (N : ℕ) :
    ∑ k ∈ range N, |c k| * a^k ≤ W := by
  let u := fun i => ‖t.z i‖
  have h0 : 0 ≤ u := fun i => norm_nonneg _
  have hf := fun F => selected t.nonneg (t.arrays F)
  have hs := summable_of_sum_le h0 hf
  have ht := hs.hasSum.tsum_fiberwise t.degree
  apply le_trans _ (Real.tsum_le_of_sum_le h0 hf)
  rw [← ht.tsum_eq]
  apply le_trans _ (ht.summable.sum_le_tsum (range N) (fun i _ =>
    tsum_nonneg (fun j : ↥(t.degree ⁻¹' {i}) => h0 j.val)))
  apply sum_le_sum
  intro k _
  have h := hs.subtype (t.degree ⁻¹' {k})
  have hk := tsum_of_norm_bounded (f := fun i : ↥(t.degree ⁻¹' {k}) =>
      t.fraction i * (t.z i).re) h.hasSum (fun i => by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (t.pos i)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (t.upper i)).trans
          (Complex.abs_re_le_norm (t.z i)))
  rw [Real.norm_eq_abs, ← t.coefficient, abs_mul,abs_of_pos (pow_pos ha k)] at hk
  exact hk

/-- Finite selections suffice at each allocated root. Each source can use
its own list of roots or a common list with zeros. -/
structure Roots (a W : ℝ) (f : ℕ → ℝ) where
  n : ℕ
  c : Fin n → ℕ → ℝ
  cost : Fin n → ℝ
  all : ∀ k, f k = ∑ i, c i k
  terms : ∀ i, Terms a (cost i) (c i)
  total : ∑ i, cost i ≤ W

theorem collect {a W : ℝ} {f : ℕ → ℝ} (ha : 0 < a) (u : Roots a W f) :
    Mass a W f := by
  have h (N : ℕ) : ∑ k ∈ range N, |f k| * a^k ≤ W := by
    calc
      _ ≤ ∑ k ∈ range N, ∑ i, |u.c i k| * a^k := by
        apply sum_le_sum
        intro k _
        rw [u.all, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ W := by
        rw [Finset.sum_comm]
        exact (sum_le_sum (fun i _ => grouping ha (u.terms i) N)).trans u.total
  have hn (n : ℕ) : 0 ≤ |f n| * a^n := by positivity
  exact ⟨summable_of_sum_range_le hn h,Real.tsum_le_of_sum_range_le hn h⟩

/-- Absolute series data aggregated over all high roots of one step.
The capital B here is the output inverse coupling. The parameter b is
the input inverse coupling. The sign of the whole increment can reverse
when counting toward finer grids. -/
structure Sources (Δ B v C : ℝ) where
  V : Type
  group : AddCommGroup V
  module : letI := group; Module ℝ V
  f : V → ℕ → ℝ
  A : V
  E : V
  P : V
  b : ℝ
  a : ℝ
  W : ℝ
  L : letI := group; letI := module; V →ₗ[ℝ] ℝ
  ha : 0 < a
  hw : 0 ≤ W
  small : 1/B ≤ a
  hb : 0 < b
  dilate : 1 ≤ b*(1/B)
  common : letI := group; ∀ X, f X 0 = f 0 0
  linear : ∀ X, f X 1 = L X
  dA : Roots a W (f A)
  dE : Roots a W (f E)
  dP : Roots a W (f P)
  fourth : letI := group; letI := module; |f (b • difference A E P) 1| * a ≤ W
  budget : W * (1/a + 2/a^2) ≤ C * (v * B^3)
  identity : |Δ| = |eval (f A) (1/B) - (eval (f E) (1/B) + eval (f P) (1/B))/2|

theorem scalar {Δ B v C : ℝ} (s : Sources Δ B v C) (hb : 0 < B) :
    Δ ≤ C * (v * B^3) / B^2 := by
  letI := s.group
  letI := s.module
  have h := AbsoluteScalar.cancellation s.ha s.hw
    (show 0 ≤ 1/B by positivity) s.small s.f s.A s.E s.P s.b s.hb
      s.dilate s.common s.L s.linear (collect s.ha s.dA) (collect s.ha s.dE)
      (collect s.ha s.dP) s.fourth
  apply (le_abs_self _).trans
  rw [s.identity]
  apply h.trans
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right s.budget (sq_nonneg B)

/-- An auxiliary partition function Z, its restricted mass T, and
the positive inner reference M. All three are from a single law. -/
structure Positive where
  Z : ℝ
  T : ℝ
  M : ℝ
  positive : 0 < M
  nonneg : 0 ≤ Z
  inner : T ≤ 11*M/10 + T/10
  omitted : Z ≤ T + Z/10

theorem auxiliary (s : Positive) : s.Z ≤ 11*s.M/8 := by
  linarith only [s.positive, s.inner, s.omitted]

/-- Input data on an actual reference rectangle. The index j is counted
from the terminal grid, so B increases toward the bare end. The
comparison mass m need not be monotone. -/
structure Box where
  n : ℕ
  B : ℕ → ℝ
  m : ℕ → ℝ
  v : ℝ
  C : ℝ
  L : ℝ
  a : ℝ
  K : ℝ
  d : ℝ
  η : ℝ
  V : ℝ
  M : ℝ
  ref : ℂ
  inner : ℂ
  stop : ℂ
  z : ℂ
  err : ℕ → ℂ
  pos : ∀ j ≤ n, 0 < B j
  grow : ∀ j < n, (1+a)*B j ≤ B (j+1)
  ha : 1 ≤ a
  hv : 0 ≤ v
  hc : 0 ≤ C
  mp : ∀ j ≤ n, 0 < m j
  E : Positive
  P : Positive
  identity : (m 0)^2 * (E.M*P.M) = M^2 * (E.Z*P.Z)
  sources : ∀ j < n, SourceRows.Step (log (m (j+1)) - log (m j)) (B j) v C ∨
    Nonempty (Sources (log (m (j+1)) - log (m j)) (B j) v C)
  hd : 0 ≤ d
  hp : 0 < η
  margin : (C/a+L)*v + η ≤ d/2
  large : log 2 ≤ η * B 0
  small : 2 * (11/8) * exp K * exp (-(η * B 0)) ≤ 1/9
  discrepancy : z-stop = ∑ j ∈ range (n+1), err j
  events : ∀ j ≤ n, err j = 0 ∨
    Nonempty (Event ‖err j‖ (m j) (K+L*v*B j) (d*B j))
  magnitude : ‖ref‖ = M
  core : ‖inner-ref‖ ≤ M/10
  ring : ‖stop-inner‖ ≤ V/10
  total : V ≤ 11*M/10+V/10

variable (r : Box)

theorem Box.base (s : Box) : s.m 0 ≤ 11*s.M/8 := by
  have em := s.E.positive
  have pm := s.P.positive
  have hm : 0 ≤ s.M := s.magnitude ▸ norm_nonneg s.ref
  have upper := mul_le_mul (auxiliary s.E) (auxiliary s.P)
    s.P.nonneg (by positivity)
  have square : (s.m 0)^2 ≤ (11*s.M/8)^2 := by
    rw [← mul_le_mul_iff_left₀ (mul_pos em pm),s.identity]
    apply le_trans (mul_le_mul_of_nonneg_left upper (sq_nonneg s.M))
    exact le_of_eq (by ring)
  nlinarith only [hm,square,s.mp 0 (Nat.zero_le _)]

theorem unit (j : ℕ) (hj : j ≤ r.n) :
    log (r.m j) ≤ log (r.m 0) + (r.C/r.a)*r.v*r.B j := by
  refine AbsoluteMass.reference (R := fun i => log (r.m i))
    (show 0 < r.a by linarith [r.ha]) r.hc r.hv
    (fun i hi => r.pos i (hi.trans hj))
    (fun i hi => r.grow i (hi.trans_le hj))
    le_rfl ?_
  intro i hi
  have hp := r.pos i (hi.trans_le hj).le
  rcases r.sources i (hi.trans_le hj) with s | legacy
  · exact (le_abs_self _).trans (SourceRows.increment s hp r.hv)
  · obtain ⟨s⟩ := legacy
    exact scalar s hp

theorem error (j : ℕ) (hj : j ≤ r.n) :
    ‖r.err j‖ ≤ (11*r.M/8)*exp r.K * exp (-(r.η*r.B j)) := by
  have m0 := r.mp 0 (Nat.zero_le _)
  have M0 := m0.trans_le r.base
  have mb := r.mp j hj
  have b := r.pos j hj
  rcases r.events j hj with he | hs
  · rw [he,norm_zero]
    exact (mul_pos (mul_pos M0 (exp_pos _)) (exp_pos _)).le
  obtain ⟨s⟩ := hs
  have e := (div_le_iff₀ mb).mp (bound s (mul_nonneg r.hd b.le))
  refine e.trans ?_
  calc
    _ ≤ exp r.K * exp (-(r.η*r.B j)) * r.m 0 := by
      rw [← exp_log mb, ← exp_log m0, ← exp_add, ← exp_add, ← exp_add]
      apply exp_le_exp.mpr
      linarith only [unit r j hj, mul_le_mul_of_nonneg_right r.margin b.le]
    _ ≤ exp r.K * exp (-(r.η*r.B j)) * (11*r.M/8) :=
      mul_le_mul_of_nonneg_left r.base (by positivity)
    _ = _ := by ring

theorem tails :
    ∑ j ∈ range (r.n+1), exp (-(r.η*r.B j)) ≤ 2 * exp (-(r.η*r.B 0)) := by
  let f := fun j => exp (-(r.η*r.B j))
  have aux (n : ℕ) (hn : n ≤ r.n) :
      log 2 ≤ r.η*r.B n ∧
      (∑ j ∈ range (n+1), f j) + f n ≤ 2 * f 0 := by
    induction n with
    | zero =>
      exact ⟨r.large, by rw [sum_range_one]; exact le_of_eq (by ring)⟩
    | succ n ih =>
      have hn' : n < r.n := hn
      obtain ⟨h1,h2⟩ := ih hn'.le
      have h3 : 2*r.B n ≤ r.B (n+1) := by
        linarith only [r.grow n hn',
          mul_le_mul_of_nonneg_right r.ha (r.pos n hn'.le).le]
      have h4 := mul_le_mul_of_nonneg_left h3 r.hp.le
      have decay : 2 * f (n+1) ≤ f n := by
        unfold f
        rw [← exp_log (show (0 : ℝ) < 2 by norm_num), ← exp_add]
        apply exp_le_exp.mpr
        linarith only [h1,h4]
      rw [sum_range_succ _ (n+1)]
      exact ⟨by linarith only [h1,h4,mul_pos r.hp (r.pos n hn'.le)],
        by linarith only [decay,h2]⟩
  exact le_trans (le_add_of_nonneg_right (exp_pos _).le) (aux r.n le_rfl).2

theorem signed_error : ‖r.z - r.stop‖ ≤ r.M/9 := by
  have m := (r.mp 0 (Nat.zero_le _)).trans_le r.base
  have h : 0 < r.M := by linarith
  rw [r.discrepancy]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (sum_le_sum fun j hj => error r j (Nat.le_of_lt_succ (mem_range.mp hj)))
  rw [← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (tails r) (by positivity))
  linarith only [mul_le_mul_of_nonneg_left r.small h.le]

/-- In particular z cannot vanish, even though it was only specified by
the telescoping identity with signed terms. -/
theorem trace :
    2*r.M/3 ≤ ‖r.z‖ ∧ ‖r.z‖ ≤ 4*r.M/3 :=
  (AbsoluteMass.terminal r.magnitude r.core r.ring r.total (signed_error r)).2.2

theorem reference_ratio (j : ℕ) (hj : j ≤ r.n) :
    log (r.m j / ‖r.z‖) ≤ log (33/16) + (r.C/r.a)*r.v*r.B j := by
  have m := r.mp 0 (Nat.zero_le _)
  have hz : 0 < ‖r.z‖ := by linarith only [r.base,m,(trace r).1]
  have h : r.m 0 / ‖r.z‖ ≤ 33/16 := by
    rw [div_le_iff₀ hz]
    linarith only [r.base,(trace r).1]
  have h' := Real.log_le_log (div_pos m hz) h
  rw [log_div m.ne' hz.ne'] at h'
  rw [log_div (r.mp j hj).ne' hz.ne']
  linarith only [unit r j hj,h']

/-- Transfer the calibration to a target from the box identity and
pressure inequalities. At D = 0 the result is the absolute mass bound. -/
theorem target (j : ℕ) (hj : j ≤ r.n)
    {I M Z D w J N e dE dP dA q : ℝ}
    (hz : 0 < Z) (hm : 0 < M) (hw : 0 ≤ w)
    (transfer : log (M/Z) = w*log (r.m j / ‖r.z‖) + e + (dE+dP)/2 - dA)
    (cover : e ≤ w*J) (eMono : dE ≤ 0) (pMono : dP ≤ 0) (secant : -7*w*N ≤ dA)
    (hd : 0 ≤ D) (s : Event I M (r.L * (w*r.v*r.B j + q/r.B j)) D) :
    I / Z ≤ exp (w*(log (33/16) + J + 7*N) + r.L*q / r.B j +
      ((r.C/r.a + r.L)*(w*r.v))*r.B j - D/2) := by
  have h := mul_le_mul_of_nonneg_left (reference_ratio r j hj) hw
  calc
    _ = I / M * (M/Z) := by field_simp
    _ ≤ exp (r.L * (w*r.v*r.B j + q/r.B j)-D/2) * (M/Z) :=
      mul_le_mul_of_nonneg_right (bound s hd) (by positivity)
    _ = exp (r.L * (w*r.v*r.B j + q/r.B j)-D/2 + log (M/Z)) := by
      rw [exp_add,exp_log (div_pos hm hz)]
    _ ≤ _ := by
      rw [exp_le_exp,transfer,mul_add r.L, ← mul_div_assoc]
      linarith only [h,cover,eMono,pMono,secant]

end
end YMCS.Calibration
