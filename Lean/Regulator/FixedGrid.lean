import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum

/-!
# Uniqueness at a fixed observation grid

This file checks the scalar norm argument in Sections 4, 5 and 7 of
docs/torus-existence.md. The RG interval inequalities are explicit
hypotheses. No assertion about an integral is postulated as an axiom.
Indices increase towards the ultraviolet.
-/

open Finset Filter
open scoped Topology

namespace YMCS.FixedGrid

/-- Split off the coarsest term of an interval of integer scales. -/
private lemma split_first (f : ℕ → ℝ) {k n : ℕ} (h : k < n) :
    ∑ j ∈ Ico k n, f j = f k + ∑ j ∈ Ico (k+1) n, f j := by
  rw [← sum_Ico_consecutive f (Nat.le_succ k) h, Nat.Ico_succ_singleton,
    sum_singleton]

/-- A finite bound. The constant K occurs once for the boundary datum
even if it exceeds one. Only the feedback weights exponentiate. -/
theorem backward_bound {d w : ℕ → ℝ} {K : ℝ} (hK : 1 ≤ K)
    (hd : ∀ i, 0 ≤ d i) (hw : ∀ i, 0 ≤ w i)
    (recurrence : ∀ i n : ℕ, i < n →
      d i ≤ K * d n + ∑ j ∈ Ico i n, w j * d (j+1))
    {i n : ℕ} (hin : i ≤ n) :
    d i ≤ K * d n * Real.exp (∑ j ∈ Ico i n, w j) := by
  let E (k : ℕ) := K * d n + ∑ j ∈ Ico k n, w j * d (j+1)
  have major : ∀ k ≤ n, d k ≤ E k := by
    intro k hk
    rcases hk.eq_or_lt with rfl | h
    · simpa [E] using mul_le_mul_of_nonneg_right hK (hd k)
    · exact recurrence k n h
  refine (major i hin).trans ?_
  refine Nat.decreasingInduction'
    (P := fun k => E k ≤ K * d n * Real.exp (∑ j ∈ Ico k n, w j))
    ?_ hin ?_
  · intro k hk _ ih
    have id : E k = w k * d (k+1) + E (k+1) := by
      dsimp [E]
      rw [split_first _ hk]
      ring
    have he := (hd (k+1)).trans (major (k+1) hk)
    calc
      E k = w k * d (k+1) + E (k+1) := id
      _ ≤ w k * E (k+1) + E (k+1) :=
        add_le_add_left (mul_le_mul_of_nonneg_left (major (k+1) hk) (hw k)) _
      _ = (w k + 1) * E (k+1) := by ring
      _ ≤ Real.exp (w k) * (K * d n * Real.exp (∑ j ∈ Ico (k+1) n, w j)) :=
        mul_le_mul (Real.add_one_le_exp _) ih he (Real.exp_pos _).le
      _ = _ := by rw [split_first w hk, Real.exp_add]; ring
  · simp [E]

/-- No smallness is required at the coarsest scale. -/
theorem backward_unique {d w : ℕ → ℝ} {K : ℝ} (hK : 1 ≤ K)
    (hd : ∀ i, 0 ≤ d i) (hw : ∀ i, 0 ≤ w i)
    (hsum : Summable w) (boundary : Tendsto d atTop (𝓝 0))
    (recurrence : ∀ i n : ℕ, i < n →
      d i ≤ K * d n + ∑ j ∈ Ico i n, w j * d (j+1)) :
    ∀ i, d i = 0 := by
  intro i
  have lim : Tendsto (fun n => K * d n * Real.exp (∑' j, w j)) atTop (𝓝 0) := by
    simpa using (boundary.const_mul K).mul_const (Real.exp (∑' j, w j))
  refine le_antisymm (ge_of_tendsto lim ?_) (hd i)
  filter_upwards [eventually_ge_atTop i] with n hin
  apply (backward_bound hK hd hw recurrence hin).trans
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (hsum.sum_le_tsum _ (fun j _ => hw j)))
    (mul_nonneg (le_trans zero_le_one hK) (hd n))

/-- The marginal singleton inequality (4). The prescribed endpoint error
tends to zero due to the common stationary normalization. -/
theorem field_unique {d : ℕ → ℝ} {r K A M : ℝ} (hK : 1 ≤ K)
    (hr : 0 < r) (hr1 : r < 1) (hA : 0 ≤ A)
    (hd : ∀ i, 0 ≤ d i) (boundary : ∀ i, d i ≤ M * r^i)
    (recurrence : ∀ i n : ℕ, i < n →
      d i ≤ K * d n + A * ∑ j ∈ Ico i n, r^j * d (j+1)) :
    ∀ i, d i = 0 := by
  have lim : Tendsto (fun i : ℕ => M * r^i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul M
  have hd0 := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds lim hd boundary
  apply backward_unique (w := fun j => A * r^j) hK hd
    (fun i => mul_nonneg hA (pow_nonneg hr.le _))
    ((summable_geometric_of_lt_one hr.le hr1).mul_left A) hd0
  intro i n hin
  simpa only [mul_sum, mul_assoc] using recurrence i n hin

/-- The centered density inequality (3). With r the reciprocal dilation,
A includes the reciprocal coupling at grid zero. Multiplication by r^i
changes the feedback weight at j from A*r^j to (A/r)*r^j. -/
theorem density_unique {d : ℕ → ℝ} {r K A M : ℝ} (hK : 1 ≤ K)
    (hr : 0 < r) (hr1 : r < 1) (hA : 0 ≤ A)
    (hd : ∀ i, 0 ≤ d i) (bounded : ∀ i, d i ≤ M)
    (recurrence : ∀ i n : ℕ, i < n →
      d i ≤ K * r^(n-i) * d n +
            A * ∑ j ∈ Ico i n, r^(j-i) * r^j * d (j+1)) :
    ∀ i, d i = 0 := by
  let D (i : ℕ) := r^i * d i
  have hD (i : ℕ) : 0 ≤ D i := mul_nonneg (pow_nonneg hr.le _) (hd i)
  have bound (i : ℕ) : D i ≤ M * r^i := by
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (bounded i) (pow_nonneg hr.le _)
  have recD (i n : ℕ) (hin : i < n) :
      D i ≤ K * D n + (A/r) * ∑ j ∈ Ico i n, r^j * D (j+1) := by
    refine (mul_le_mul_of_nonneg_left (recurrence i n hin)
      (pow_nonneg hr.le i)).trans_eq ?_
    rw [mul_add, mul_sum, mul_sum, mul_sum]
    congr 1
    · dsimp [D]
      calc
        _ = K * ((r^i * r^(n-i)) * d n) := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hin.le]
    · apply Finset.sum_congr rfl
      intro j hj
      have poweq : r^i * r^(j-i) = r^j := by
        rw [← pow_add, Nat.add_sub_of_le (mem_Ico.mp hj).1]
      dsimp [D]
      rw [pow_succ]
      calc
        _ = A * (r^i * r^(j-i)) * r^j * d (j+1) := by ring
        _ = _ := by rw [poweq]; field_simp
  have hzero := field_unique hK hr hr1 (div_nonneg hA hr.le) hD bound recD
  intro i
  exact (mul_eq_zero.mp (hzero i)).resolve_left (pow_ne_zero _ hr.ne')

/-- The two logarithmic periods cannot be commensurable, even for
a composite odd subdivision. -/
theorem irrational_log_ratio {l m : ℕ} (hl : 1 < l) (hm : 1 < m)
    (even : Even l) (odd : Odd m) :
    Irrational (Real.log (l : ℝ) / Real.log (m : ℝ)) := by
  have pl : 1 < (l : ℝ) := by exact_mod_cast hl
  have pm : 1 < (m : ℝ) := by exact_mod_cast hm
  rintro ⟨q, hq⟩
  have pos : (0 : ℝ) < q := by rw [hq]; exact div_pos (Real.log_pos pl) (Real.log_pos pm)
  have pnum : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast pos)
  have ncast : (q.num.toNat : ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg pnum.le
  rw [Rat.cast_def] at hq
  have den : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have eq : (l : ℝ)^q.den = (m : ℝ)^q.num.toNat := by
    apply Real.log_injOn_pos
    · exact pow_pos (lt_trans zero_lt_one pl) _
    · exact pow_pos (lt_trans zero_lt_one pm) _
    rw [Real.log_pow, Real.log_pow, ncast]
    have h := (div_eq_div_iff den (Real.log_pos pm).ne').mp hq
    linarith
  have powers : l^q.den = m^q.num.toNat := by exact_mod_cast eq
  have hev := even.pow_of_ne_zero q.den_pos.ne'
  rw [powers] at hev
  exact (Nat.not_even_iff_odd.mpr odd.pow) hev

/-- A continuous limiting value in a logarithmic coordinate is constant
once two independent refinements fix it. -/
theorem two_periods {Y : Type*} [TopologicalSpace Y] [T2Space Y] {F : ℝ → Y}
    {p q : ℝ} (hi : Irrational (p / q)) (cont : Continuous F)
    (hp : Function.Periodic F p) (hq : Function.Periodic F q) :
    ∀ x y, F x = F y := by
  have periods (w : ℝ) (hw : w ∈ AddSubgroup.closure ({p,q} : Set ℝ)) :
      Function.Periodic F w := by
    induction hw using AddSubgroup.closure_induction with
    | mem z hz =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hp
      · exact hq
    | zero => intro x; rw [add_zero]
    | add _ _ _ _ h₁ h₂ => exact h₁.add_period h₂
    | neg _ _ h => exact h.neg
  intro x y
  have h : Set.EqOn (fun z => F (y + z)) (fun _ => F y)
      (AddSubgroup.closure ({p,q} : Set ℝ) : Set ℝ) := fun _ hw => periods _ hw y
  have hc := h.closure (cont.comp (continuous_const.add continuous_id)) continuous_const
  rw [(dense_addSubgroupClosure_pair_iff.mpr hi).closure_eq] at hc
  simpa using hc (Set.mem_univ (x-y))

section Calendar
variable {Y : Type*} [MetricSpace Y] {f F : ℝ → Y} {p q : ℝ}

/-- x is the logarithm of the initial inverse spacing, n is the depth.
Convergence permits varying the starting scale while the depth grows. -/
def RayLimit (f F : ℝ → Y) (p : ℝ) : Prop :=
  ∀ x : ℝ, Tendsto (fun z : ℝ × ℕ => f (z.1 + z.2 * p))
    (𝓝 x ×ˢ atTop) (𝓝 (F x))

private lemma local_ray (lim : RayLimit f F p) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 x, ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ U, dist (f (y + n*p)) (F x) < ε := by
  obtain ⟨U, hU, T, hT, h⟩ := mem_prod_iff.mp (Metric.tendsto_nhds.mp (lim x) ε hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop, n ∈ T from hT)
  exact ⟨U, hU, N, fun n hn y hy => h (a := (y,n)) ⟨hy, hN n hn⟩⟩

private lemma one_ray (lim : RayLimit f F p) (x : ℝ) :
    Tendsto (fun n : ℕ => f (x + n*p)) atTop (𝓝 (F x)) :=
  (lim x).comp (tendsto_const_nhds.prodMk tendsto_id)

/-- The coarse-limit function is continuous even if the original
cutoff function jumps when lattice counts are rounded. -/
theorem ray_continuous (lim : RayLimit f F p) : Continuous F := by
  refine Metric.continuous_iff'.mpr ?_
  intro x ε hp
  obtain ⟨U, hU, N, hN⟩ := local_ray lim x (half_pos hp)
  filter_upwards [hU] with y hy
  have h := (one_ray lim y).dist (tendsto_const_nhds (x := F x))
  refine lt_of_le_of_lt (le_of_tendsto h ?_) (half_lt_self hp)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (hN n hn y hy).le

/-- One refinement is a shift in depth. -/
theorem ray_periodic (lim : RayLimit f F p) : Function.Periodic F p := by
  intro x
  apply tendsto_nhds_unique (one_ray lim (x+p))
  have h := (one_ray lim x).comp (tendsto_add_atTop_nat 1)
  apply h.congr'
  filter_upwards with n
  dsimp
  push_cast
  congr 1
  ring

/-- A compact fundamental interval admits a common depth beyond which
the estimates hold. This uses no quantitative rate in the initial scale. -/
private lemma uniform_ray (lim : RayLimit f F p) (constant : ∀ x y, F x = F y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ Set.Icc 0 p, dist (f (y + n*p)) (F 0) < ε := by
  let P (s : Set ℝ) := ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ s, dist (f (y + n*p)) (F 0) < ε
  refine isCompact_Icc.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨0, by simp⟩
  · rintro s t hst ⟨N, hN⟩
    exact ⟨N, fun n hn y hy => hN n hn y (hst hy)⟩
  · rintro s t ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, ?_⟩
    intro n hn y hy
    rcases hy with hy | hy
    · exact hN n (le_trans (le_max_left _ _) hn) y hy
    · exact hM n (le_trans (le_max_right _ _) hn) y hy
  · intro x _
    obtain ⟨U, hU, N, hN⟩ := local_ray lim x hε
    rw [constant x 0] at hN
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, N, hN⟩

/-- Ordinary and exceptional meshes have the same fixed-scale limit.
Then there is a limit through all real logarithmic inverse spacings. -/
theorem all_spacings (lim : RayLimit f F p) (hp : 0 < p)
    (hi : Irrational (p/q))
    (extra : ∀ x, Tendsto (fun n : ℕ => f ((x+q) + n*p)) atTop (𝓝 (F x))) :
    Tendsto f atTop (𝓝 (F 0)) := by
  have per : Function.Periodic F q := fun x =>
    tendsto_nhds_unique (one_ray lim (x+q)) (extra x)
  have constant := two_periods hi (ray_continuous lim) (ray_periodic lim) per
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_ray lim constant hε
  filter_upwards [eventually_ge_atTop ((N : ℝ) * p)] with y hy
  let n := ⌊y / p⌋₊
  have hdiv := (le_div_iff₀ hp).mpr hy
  have hn : N ≤ n := Nat.le_floor hdiv
  have h0 : 0 ≤ y / p := le_trans (Nat.cast_nonneg _) hdiv
  have low : (n : ℝ) * p ≤ y := (le_div_iff₀ hp).mp (Nat.floor_le h0)
  have high : y < ((n : ℝ) + 1) * p := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have inI : y - (n : ℝ) * p ∈ Set.Icc 0 p := by
    constructor <;> linarith
  simpa only [sub_add_cancel] using hN n hn _ inI

end Calendar

section Approximation

variable {α Y : Type*} [MetricSpace Y] {L : Filter α}
  {u : α → Y} {w : ℕ → Y} {δ : ℕ → ℝ}

/-- The order of the quantifiers matters. At each fixed h, the incoming
cutoff is allowed to depend on h in an entirely uncontrolled way. -/
def Approximates (L : Filter α) (u : α → Y) (w : ℕ → Y) (δ : ℕ → ℝ) : Prop :=
  ∀ᶠ h in atTop, ∀ᶠ i in L, dist (u i) (w h) ≤ δ h

/-- The approximants may vary with the cutoff. Only their fixed-grid
limit w is needed. In particular no uniform convergence in h is used. -/
theorem from_reduced {v : ℕ → α → Y}
    (error : ∀ᶠ h in atTop, ∀ᶠ i in L, dist (u i) (v h i) ≤ δ h)
    (limit : ∀ᶠ h in atTop, Tendsto (v h) L (𝓝 (w h))) :
    Approximates L u w (fun h => δ h + 1 / ((h : ℝ) + 1)) := by
  filter_upwards [error, limit] with h he hl
  have pos : (0 : ℝ) < 1 / ((h : ℝ) + 1) := by positivity
  filter_upwards [he, Metric.tendsto_nhds.mp hl _ pos] with i hi hj
  exact (dist_triangle _ (v h i) _).trans (add_le_add hi hj.le)

/-- The limiting values on successively finer observation grids are
Cauchy. The cutoff need only be common for each pair. -/
theorem grid_cauchy [L.NeBot] (small : Tendsto δ atTop (𝓝 0))
    (approx : Approximates L u w δ) : CauchySeq w := by
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  obtain ⟨N, hn⟩ := eventually_atTop.mp
    (approx.and ((tendsto_order.mp small).2 _ (half_pos hε)))
  refine ⟨N, ?_⟩
  intro h hh k hk
  obtain ⟨i, hi, ki⟩ := ((hn h hh).1.and (hn k hk).1).exists
  rw [dist_comm] at hi
  exact (dist_triangle _ (u i) _).trans_lt
    ((add_lt_add (hi.trans_lt (hn h hh).2) (ki.trans_lt (hn k hk).2)).trans_eq
      (add_halves ε))

/-- Return from the approximating chart to the original integral. -/
theorem return_to_original {y : Y} (small : Tendsto δ atTop (𝓝 0))
    (approx : Approximates L u w δ) (lim : Tendsto w atTop (𝓝 y)) :
    Tendsto u L (𝓝 y) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨h, hh, hd, hl⟩ := (approx.and
    (((tendsto_order.mp small).2 _ (half_pos hε)).and
    (Metric.tendsto_nhds.mp lim _ (half_pos hε)))).exists
  filter_upwards [hh] with i hi
  exact (dist_triangle _ (w h) _).trans_lt
    ((add_lt_add (hi.trans_lt hd) hl).trans_eq (add_halves ε))

/-- The two limits exist and agree. -/
theorem fixed_grid_limit [CompleteSpace Y] [L.NeBot]
    (small : Tendsto δ atTop (𝓝 0)) (approx : Approximates L u w δ) :
    ∃ y, Tendsto w atTop (𝓝 y) ∧ Tendsto u L (𝓝 y) := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (grid_cauchy small approx)
  exact ⟨y, hy, return_to_original small approx hy⟩

end Approximation

/-- Concrete mesh version of the calendar step. g is evaluated at the
physical lattice spacing. Only the ordinary ray needs locally varying
starting scales. -/
theorem through_positive_mesh {Y : Type*} [MetricSpace Y] {g F : ℝ → Y}
    {l m : ℕ} (hl : 1 < l) (hm : 1 < m) (he : Even l) (ho : Odd m)
    (ordinary : ∀ x : ℝ, Tendsto (fun z : ℝ × ℕ => g (Real.exp (-z.1) / (l : ℝ)^z.2))
      (𝓝 x ×ˢ atTop) (𝓝 (F x)))
    (extra : ∀ x : ℝ, Tendsto
      (fun n : ℕ => g (Real.exp (-x) / (m : ℝ) / (l : ℝ)^n)) atTop (𝓝 (F x))) :
    Tendsto g (𝓝[>] 0) (𝓝 (F 0)) := by
  have pl : 1 < (l : ℝ) := by exact_mod_cast hl
  have pm : 1 < (m : ℝ) := by exact_mod_cast hm
  have hl' := lt_trans zero_lt_one pl
  have hm' := lt_trans zero_lt_one pm
  let f (t : ℝ) := g (Real.exp (-t))
  have eval (x : ℝ) (n : ℕ) :
      f (x + n * Real.log l) = g (Real.exp (-x) / (l : ℝ)^n) := by
    dsimp [f]
    rw [neg_add, Real.exp_add, Real.exp_neg (n * _), Real.exp_nat_mul, Real.exp_log hl',
      div_eq_mul_inv]
  have ray : RayLimit f F (Real.log l) := by
    intro x
    simpa only [eval] using ordinary x
  have other : ∀ x : ℝ, Tendsto
      (fun n : ℕ => f ((x + Real.log m) + n * Real.log l)) atTop (𝓝 (F x)) := by
    intro x
    simp only [eval, neg_add, Real.exp_add, Real.exp_neg (Real.log m),
      Real.exp_log hm', ← div_eq_mul_inv]
    exact extra x
  have lim := all_spacings ray (Real.log_pos pl) (irrational_log_ratio hl hm he ho) other
  apply (lim.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  simp only [Function.comp_apply, f, neg_neg, Real.exp_log (show 0 < a from ha)]

end YMCS.FixedGrid
