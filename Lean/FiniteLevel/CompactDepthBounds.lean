import FiniteLevel

/-!
# A cutoff-depth estimate with a delayed return to the small-field region
The result is conditional on local measure comparisons. It avoids summing
a depth-dependent absolute error after division by the terminal integral.
-/
set_option autoImplicit false
noncomputable section
open Real Finset
namespace YMCS.Marked.FiniteLevel.Depth

/-- T is the restricted modulus, M the modulus on the larger chart, and
Z the complex restricted integral. The first-failure cost is h. The
inflation incurred in passing to the next restricted modulus is P.
The delay index back i is the last earlier index used to control M (i+1). -/
structure Data where
  T : ℕ → ℝ
  M : ℕ → ℝ
  Z : ℕ → ℂ
  original : ℂ
  h : ℕ → ℝ
  P : ℕ → ℝ
  back : ℕ → ℕ
  err : ℕ → ℝ

/-- Positive envelopes. X will be exp(a β), Q will be exp(b β) with b < a. -/
structure Scales where
  X : ℕ → ℝ
  Q : ℕ → ℝ

variable {D : Data} {S : Scales} {N i j : ℕ}

structure Local (D : Data) (N : ℕ) : Prop where
  t : ∀ i, i ≤ N → 0 ≤ D.T i
  m : ∀ i, i ≤ N → 0 ≤ D.M i
  initial : D.M 0 ≤ 2*D.T 0
  prev : ∀ i, i < N → D.back i ≤ i
  nn : ∀ i, i < N → 0 ≤ D.h i ∧ 0 ≤ D.err i
  real_step : ∀ i, i < N → D.T i ≤ D.P i * D.T (i+1) + D.h i * D.M i
  complex_step : ∀ i, i < N → ‖D.Z i - D.Z (i+1)‖ ≤ D.h i * (D.M i + D.M (i+1))
  delay : ∀ i, i < N →
    D.M (i+1) ≤ 2 * D.T (D.back i) + D.err i * D.M (D.back i)

structure Budget (D : Data) (S : Scales) (N : ℕ) : Prop where
  big : ∀ i, i ≤ N → 4 ≤ S.X i
  pos : ∀ i, i ≤ N → 0 < S.Q i
  carry : ∀ i, i < N → 2 * D.P i * S.Q (i+1) ≤ S.Q i
  dominate : ∀ i, i < N → 3 * S.X (i+1) * S.Q i ≤ S.X i * S.Q (i+1)
  early : ∀ i, i < N → D.h i * S.X i ^ 2 ≤ 1
  late : ∀ i, i < N → 3 * D.h i * S.X (i+1) ^ 2 ≤ 1
  back_cost : ∀ i, i < N → 4 * S.Q (D.back i) ≤ S.X (i+1) * S.Q (i+1)
  back_err : ∀ i, i < N → D.err i * S.X (D.back i) ≤ 2

structure Good (D : Data) (S : Scales) (i : ℕ) : Prop where
  cap : D.M i ≤ S.X i * D.T i
  ratio : ∀ h, h ≤ i → D.T h * S.Q i ≤ S.Q h * D.T i
  signed : ‖D.original - D.Z i‖ * S.X i ≤ D.T i

lemma Budget.xpos (w : Budget D S N) (v : i ≤ N) : 0 < S.X i :=
  lt_of_lt_of_le (by norm_num) (w.big _ v)

lemma absorb {h X M T P : ℝ} (p : 4 ≤ X) (q : 0 ≤ h) (t : 0 ≤ T)
    (b : h*X^2 ≤ 1) (c : M ≤ X*T) (v : T ≤ P+h*M) : T ≤ 2*P := by
  have x : 0 ≤ X := by linarith only [p]
  have f : 2*(h*X) ≤ 1 := by
    nlinarith only [b,mul_le_mul_of_nonneg_left (show 2 ≤ X by linarith only [p]) (mul_nonneg q x)]
  linarith only [v,mul_le_mul_of_nonneg_left c q,mul_le_mul_of_nonneg_right f t]

lemma combine {x y z a b c : ℝ} (p : 0 < b) (q : 0 ≤ a) (t : 0 ≤ c)
    (u : x*b ≤ a*y) (v : y*c ≤ b*z) : x*c ≤ a*z := by
  apply le_of_mul_le_mul_left _ p
  linarith only [mul_le_mul_of_nonneg_right u t,mul_le_mul_of_nonneg_left v q]

lemma step_ratio (l : Local D N) (w : Budget D S N) (v : i < N)
    (a : Good D S i) : D.T i * S.Q (i+1) ≤ S.Q i * D.T (i+1) := by
  have h := absorb (w.big i v.le) (l.nn _ v).1 (l.t _ v.le)
    (w.early _ v) a.cap (l.real_step _ v)
  linarith only [mul_le_mul_of_nonneg_right h (w.pos (i+1) v).le,
    mul_le_mul_of_nonneg_right (w.carry _ v) (l.t (i+1) v)]

lemma step_all (l : Local D N) (w : Budget D S N) (v : i < N)
    (a : Good D S i) : ∀ h, h ≤ i+1 → D.T h * S.Q (i+1) ≤ S.Q h * D.T (i+1) := by
  intro h g
  rcases Nat.eq_or_lt_of_le g with rfl|k
  · exact le_of_eq (mul_comm _ _)
  exact combine (w.pos i v.le) (w.pos h (by omega)).le (w.pos (i+1) v).le
    (a.ratio h (by omega)) (step_ratio l w v a)

lemma step_cap (l : Local D N) (w : Budget D S N) (v : i < N)
    (a : Good D S i) (u : Good D S (D.back i)) : D.M (i+1) ≤ S.X (i+1) * D.T (i+1) := by
  have p := l.prev i v
  have g := l.t (D.back i) (by omega)
  have e : D.M (i+1) ≤ 4 * D.T (D.back i) := by
    linarith only [l.delay i v,mul_le_mul_of_nonneg_left u.cap (l.nn _ v).2,
      mul_le_mul_of_nonneg_right (w.back_err _ v) g]
  have m := step_all l w v a (D.back i) (by omega)
  apply le_of_mul_le_mul_right _ (w.pos (i+1) v)
  linarith only [m,mul_le_mul_of_nonneg_right e (w.pos (i+1) v).le,
    mul_le_mul_of_nonneg_right (w.back_cost _ v) (l.t (i+1) v)]


lemma step_signed (l : Local D N) (w : Budget D S N) (v : i < N) (a : Good D S i)
    (u : D.M (i+1) ≤ S.X (i+1) * D.T (i+1)) :
    ‖D.original - D.Z (i+1)‖ * S.X (i+1) ≤ D.T (i+1) := by
  have x := w.xpos (i:=i) v.le
  have y := w.xpos (i:=i+1) v
  have t := l.t i v.le
  have z := l.t (i+1) v
  have d := (l.nn _ v).1
  have f : 3*S.X (i+1)*D.T i ≤ S.X i * D.T (i+1) := by
    apply le_of_mul_le_mul_right _ (w.pos (i+1) v)
    linarith only [mul_le_mul_of_nonneg_left (step_ratio l w v a) (show 0 ≤ 3*S.X (i+1) by positivity),
      mul_le_mul_of_nonneg_right (w.dominate i v) z]
  have f₀ : 3*‖D.original - D.Z i‖ * S.X (i+1) ≤ D.T (i+1) := by
    apply le_of_mul_le_mul_right _ x
    linarith only [f,mul_le_mul_of_nonneg_right a.signed (show 0 ≤ 3*S.X (i+1) by positivity)]
  have f₁ : 3*D.h i*D.M i*S.X (i+1) ≤ D.T (i+1) := by
    apply le_of_mul_le_mul_right _ x
    have b : D.h i * D.M i * S.X i ≤ D.T i := by
      linarith only [mul_le_mul_of_nonneg_left a.cap (mul_nonneg d x.le),
        mul_le_mul_of_nonneg_right (w.early i v) t]
    linarith only [f,mul_le_mul_of_nonneg_left b (show 0 ≤ 3*S.X (i+1) by positivity)]
  have f₂ : 3*D.h i*D.M (i+1)*S.X (i+1) ≤ D.T (i+1) := by
    linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ 3*D.h i*S.X (i+1) by positivity),
      mul_le_mul_of_nonneg_right (w.late i v) z]
  have k := norm_sub_le_norm_sub_add_norm_sub D.original (D.Z i) (D.Z (i+1))
  linarith only [f₀,f₁,f₂,mul_le_mul_of_nonneg_right k y.le,
    mul_le_mul_of_nonneg_right (l.complex_step i v) y.le]

theorem through (l : Local D N) (w : Budget D S N)
    (init : ‖D.original-D.Z 0‖ * S.X 0 ≤ D.T 0) (v : i ≤ N) : Good D S i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero =>
      refine ⟨l.initial.trans (mul_le_mul_of_nonneg_right
        (by linarith only [w.big 0 v]) (l.t 0 v)),?_,init⟩
      intro h e
      have := Nat.eq_zero_of_le_zero e
      rw [this,mul_comm]
    | succ i =>
      have u := l.prev i v
      have a := ih i (by omega) (by omega)
      have q := step_cap l w v a (ih _ (by omega) (by omega))
      exact ⟨q,step_all l w v a,step_signed l w v a q⟩

theorem terminal (l : Local D N) (w : Budget D S N)
    (init : ‖D.original-D.Z 0‖ * S.X 0 ≤ D.T 0) :
    ‖D.original-D.Z N‖ ≤ D.T N / S.X N :=
  (le_div_iff₀ (w.xpos (i:=N) le_rfl)).mpr (through l w init le_rfl).signed

/-- Comparison relative to a nonzero complex terminal integral costs its
absolute-to-signed ratio exactly once. -/
theorem signed_relative (l : Local D N) (w : Budget D S N)
    (init : ‖D.original-D.Z 0‖ * S.X 0 ≤ D.T 0)
    {R : ℝ} (v : D.T N ≤ R * ‖D.Z N‖) (p : D.Z N ≠ 0) :
    ‖D.original / D.Z N - 1‖ ≤ R / S.X N := by
  rw [div_sub_one p,norm_div,div_le_div_iff₀ (norm_pos_iff.mpr p) (w.xpos (i:=N) le_rfl)]
  exact (through l w init le_rfl).signed.trans v

#print axioms step_signed
#print axioms through
#print axioms terminal
#print axioms signed_relative
#print axioms absorb
#print axioms combine
#print axioms step_ratio
#print axioms step_all
#print axioms step_cap
end YMCS.Marked.FiniteLevel.Depth
