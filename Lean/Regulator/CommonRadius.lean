import RootCount

/-!
# From fixed-radius majorants to the high monomial bound

The input to the estimate is an absolute coefficient sum at a fixed
displacement radius R, after stationary substitution and before division
by z^2. Classical labels retain d = p+2, other labels d = p. The result
is a RootCount.Budget for the actual countable deletion theorem.
-/

namespace YMCS.CommonRadius
open Vertices RootCount Finset Real
noncomputable section

variable {ι α E F Y : Type*} [LinearOrder ι] [Fintype ι]
  [NormedAddCommGroup E] [MeasurableSpace E] [NormedCommRing F]
  [Fintype Y] [DecidableEq Y]
  (V : Input ι α E F) (P : Parameters)

theorem scaling {R r : ℝ} {n k : ℕ} (hr : 0 < r)
    (fits : exp 8*r ≤ R) (hp : 1 ≤ n) :
    (exp 8*r)^(n+k)/r^k ≤
      (r * (exp 8/R)^(1+k)) * R^(n+k) := by
  have hr' : 0 < R := lt_of_lt_of_le (by positivity) fits
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [show 1+j+k = 1+k+j by omega, pow_add, pow_add R]
  calc
    _ ≤ (exp 8*r)^(1+k) * R^j / r^k := by gcongr
    _ = _ := by
      rw [mul_pow, div_pow, pow_add r, pow_one]
      field_simp

def weight (R μ : ℝ) (b D : α → ℝ) (a : α) :=
  exp (3*μ*D a)*b a*R^V.d a

def slope (R : ℝ) (a : α) := (exp 8 / R)^(1+(V.d a-V.p a))

omit [LinearOrder ι] [Fintype ι] in
theorem one {μ R : ℝ} {b D : α → ℝ} (a : α)
    (fits : exp 8*P.r ≤ R) (nn : 0 ≤ b a) :
    anchorWeight V P μ b D a ≤
      P.r * (slope V R a * weight V R μ b D a) := by
  have hp := V.pos a
  have he := V.extra a
  have t := scaling (k := V.d a - V.p a) P.rp fits hp
  rw [show V.p a + (V.d a - V.p a) = V.d a by omega] at t
  unfold anchorWeight weight slope
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left t (by positivity)).trans_eq ?_
  ring

omit [LinearOrder ι] [Fintype ι] [Fintype Y] in
/-- M is a sum of costs fixed before selecting the high test radius.
In the two sectors its factors are exp(8)/R and exp(24)/R^3. -/
theorem budget {μ c R M : ℝ} {N m : ℕ} {root : α → Y}
    {d : ι → Y → ℝ} {b D : α → ℝ}
    (rate : 0 < μ) (fits : exp 8*P.r ≤ R) (hm : 0 ≤ M) (nn : ∀ a, 0 ≤ b a)
    (cost : exp (8*m)*(P.r*M)*price N μ c ≤ P.C)
    (supports : ∀ a, (V.S a).card ≤ V.d a + m)
    (cells : ∀ i, ∃ p : Y → Fin N × (Fin 3 → ℤ), Function.Injective p ∧
      ∀ y j, (((p y).2 j).natAbs : ℝ) ≤ d i y + c)
    (dist : ∀ a, ∀ i ∈ V.S a, d i (root a) ≤ D a)
    (coef : ∀ a, ‖V.coeff a‖ ≤ b a*exp (2*μ*D a))
    (major : ∀ (s : Finset α) y, (∑ a ∈ s with root a = y,
      slope V R a * weight V R μ b D a) ≤ M) :
    Budget V P μ c N m (P.r*M) root d b D := by
  refine ⟨rate, mul_nonneg P.rp.le hm, cost, supports, cells, dist, coef, ?_⟩
  intro s y
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (major s y) P.rp.le)
  rw [mul_sum]
  exact sum_le_sum fun a _ => one V P a fits (nn a)

/-- All thresholds can be fixed with one K, then one high radius.
Only the final threshold for t depends on a later cut in δ. -/
theorem choices {R M G : ℝ} (hR : 0 < R) (hM : 0 < M) (hG : 0 < G) :
    ∃ r u : ℝ, 0 < r ∧ 0 < u ∧ exp 8 * (2*r) ≤ R ∧ (2*r)*M ≤ 1 ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ r/32 →
      ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ∃ P : Parameters, P.t = t ∧ P.r = r ∧ P.δ = δ ∧ P.C = 4 ∧
          P.u = u ∧ P.t < P.u ∧ G*(t/u)^2 ≤ 1 := by
  let r := min (R/(2*exp 8)) (1/(2*M))
  have hr : 0 < r := by unfold r; positivity
  let u := r/4194304
  have hu : 0 < u := by unfold u; positivity
  have left : r * (2*exp 8) ≤ R := (le_div_iff₀ (by positivity)).mp (min_le_left ..)
  have right : r * (2*M) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨r,u,hr,hu,by linarith,by linarith,?_⟩
  intro δ hd δr
  let t₀ := min δ (u/(1+G))
  have pos : 0 < t₀ := by unfold t₀; positivity
  refine ⟨t₀,pos,?_⟩
  intro t ht small
  have a : t ≤ δ := small.trans (min_le_left ..)
  have b : t*(1+G) ≤ u := (le_div_iff₀ (by positivity)).mp (small.trans (min_le_right ..))
  have tu : t < u := by nlinarith
  have tiny : 4*u/r ≤ 1/1048576 := by
    rw [div_le_iff₀ hr]
    unfold u
    linarith
  have ball : 4*δ/r ≤ 1/4 := by rw [div_le_iff₀ hr]; linarith
  refine ⟨⟨t,r,u,δ,4,ht,hr,tu.le,a,by norm_num,tiny,ball⟩,
    rfl,rfl,rfl,rfl,rfl,tu,?_⟩
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
  have z := pow_le_pow_left₀ (by positivity) b 2
  nlinarith [sq_nonneg (t*G), mul_pos (sq_pos_of_pos ht) hG]

end
end YMCS.CommonRadius
