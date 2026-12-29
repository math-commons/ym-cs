import ConditionalSlab

/-!
# A conditional exponential moment from the one-sided heat-bath estimate

The state space and the probabilities are arbitrary. Zero probabilities
are allowed. There is no global log-Sobolev constant in the hypotheses.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab

variable {ι : Type} [Fintype ι] {p g : ι → ℝ} {a b c K s t : ℝ}

def bathMgf (p g : ι → ℝ) (s : ℝ) := ∑ i, p i * exp (s * g i)

def bathSlope (p g : ι → ℝ) (s : ℝ) :=
  (∑ i, p i * exp (s * g i) * g i) / bathMgf p g s

structure Bath (p g : ι → ℝ) (K : ℝ) : Prop where
  nn : ∀ i, 0 ≤ p i
  norm : ∑ i, p i = 1
  loss : ∀ i, ∑ j, p j * (max (g i - g j) 0)^2 ≤ K * g i

lemma Bath.pos (h : Bath p g K) (x : ℝ) : 0 < bathMgf p g x := by
  have r : ∃ i, 0 < p i := by
    by_contra! n
    have d := sum_nonpos (s:=univ) (fun i _ => n i)
    rw [h.norm] at d
    norm_num at d
  obtain ⟨i,e⟩ := r
  exact sum_pos' (fun j _ => mul_nonneg (h.nn j) (exp_pos _).le)
    ⟨i,mem_univ _,mul_pos e (exp_pos _)⟩

lemma Bath.deriv (h : Bath p g K) (x : ℝ) :
    HasDerivAt (fun u => log (bathMgf p g u)) (bathSlope p g x) x := by
  have u : HasDerivAt (bathMgf p g) (∑ i, p i * exp (x * g i) * g i) x := by
    unfold bathMgf
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [one_mul, mul_assoc] using
      (((hasDerivAt_id' x).mul_const (g i)).exp.const_mul (p i))
  exact u.log (h.pos x).ne'

lemma exp_diff_pos (a b : ℝ) :
    exp a * (a-b) ≤ exp a * (max (a-b) 0)^2 + exp (min a b) * (a-b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h)]
    simp
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
    have v := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
    rw [← exp_add,add_sub_cancel] at v
    linarith only [mul_le_mul_of_nonneg_right v (sub_nonneg.mpr h)]

lemma bath_skew (p f : ι → ℝ) :
    ∑ i, p i * ∑ j, p j * (exp (min (f i) (f j)) * (f i-f j)) = 0 := by
  let a (i j : ι) := p i * (p j * (exp (min (f i) (f j)) * (f i-f j)))
  have h : ∑ i, ∑ j, a i j = -(∑ i, ∑ j, a i j) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold a
    rw [min_comm (f j)]
    ring
  simp only [mul_sum]
  change ∑ i, ∑ j, a i j = 0
  linarith only [h]

lemma Bath.jensen (h : Bath p g K) (x : ℝ) :
    ∑ i, p i * (x * g i) ≤ log (bathMgf p g x) := by
  have z : ∑ i, p i * (x*g i - log (bathMgf p g x) + 1) ≤
      ∑ i, (p i * exp (x*g i)) / bathMgf p g x := by
    refine sum_le_sum fun i _ => ?_
    have u := mul_le_mul_of_nonneg_left (add_one_le_exp (x*g i - log (bathMgf p g x))) (h.nn i)
    rwa [exp_sub, exp_log (h.pos x),← mul_div_assoc] at u
  rw [← sum_div,show ∑ i, p i * exp (x*g i) = bathMgf p g x from rfl,
    div_self (h.pos x).ne'] at z
  simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,← sum_mul,h.norm] at z
  linarith only [z]

lemma Bath.row (h : Bath p g K) (q : 0 ≤ s) (i : ι) :
    exp (s*g i)*(s*g i - log (bathMgf p g s)) ≤
      exp (s*g i)*s^2*(K*g i) +
        ∑ j, p j * (exp (min (s*g i) (s*g j)) * (s*g i-s*g j)) := by
  have e : exp (s*g i)*(s*g i - log (bathMgf p g s)) ≤
      ∑ j, p j * (exp (s*g i)*(s*g i-s*g j)) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,h.norm]
    simp only [one_mul,mul_left_comm (p _) (exp _),← mul_sum]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (h.jensen s) (exp_pos _).le) _
  refine e.trans ?_
  have z := sum_le_sum (s:=univ) fun j _ =>
    mul_le_mul_of_nonneg_left (exp_diff_pos (s*g i) (s*g j)) (h.nn j)
  refine z.trans ?_
  simp only [mul_add, sum_add_distrib]
  refine add_le_add_left ?_ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.loss i) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have e' := mul_max_of_nonneg (g i - g j) 0 q
  rw [mul_zero] at e'
  rw [← mul_sub,← e',mul_pow]
  exact le_of_eq (by ring)

theorem Bath.entropy (h : Bath p g K) (q : 0 ≤ s) :
    s * bathSlope p g s - log (bathMgf p g s) ≤ K * s^2 * bathSlope p g s := by
  have u := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h.row q i) (h.nn i)
  simp only [mul_add,sum_add_distrib] at u
  rw [bath_skew p (fun i => s*g i),add_zero] at u
  have z : (∑ i, p i * exp (s*g i) * g i) * s -
      bathMgf p g s * log (bathMgf p g s) ≤
      (∑ i, p i * exp (s*g i) * g i) * (K*s^2) := by
    rw [show bathMgf p g s = ∑ i, p i * exp (s * g i) from rfl,sum_mul,sum_mul,sum_mul,← sum_sub_distrib]
    refine le_trans ?_ (u.trans ?_)
    · exact le_of_eq (sum_congr rfl fun i _ => by unfold bathMgf; ring)
    · exact le_of_eq (sum_congr rfl fun i _ => by ring)
  unfold bathSlope
  rw [← mul_div_assoc,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ (h.pos s),
    add_mul,div_mul_cancel₀ _ (h.pos s).ne']
  linarith only [z]

theorem Bath.control (h : Bath p g K) (b : ℝ) :
    EntropyControl (fun x => log (bathMgf p g x)) (bathSlope p g) K b :=
  ⟨by simp [bathMgf,h.norm],fun x _ => h.deriv x,fun _ e => h.entropy e.1.le⟩

theorem Bath.pressure (h : Bath p g K) (u : 0 < s) (v : K*s < 1) :
    log (bathMgf p g s) ≤ s*((∑ i, p i * g i)/(1-K*s)) :=
  (h.control s).pressure u v (by simp [bathSlope,bathMgf,h.norm])

variable {ζ : Type} [Fintype ζ] {q : ζ → ι → ℝ} {m : ζ → ℝ}
  {w : ζ → ℝ} {F : ζ → ι → ℝ} {J : ℝ}

/-- Two consecutive conditional estimates add their coefficients.
The second resampling acts on the conditional mean, so it incorporates
the dependence of the conditional law on the retained coordinates. -/
theorem double_bath (y : ∀ z, Bath (q z) (F z) K)
    (e : ∀ z, ∑ i, q z i * F z i = m z) (x : Bath w m J)
    (u : 0 < s) (v : (K+J)*s < 1) (j : 0 ≤ J) :
    log (∑ z, w z * bathMgf (q z) (F z) s) ≤
      s*((∑ z, w z * m z)/(1-(K+J)*s)) := by
  have k : K*s < 1 := by linarith only [v,mul_nonneg j u.le]
  have d := sub_pos.mpr k
  have a : J*(s/(1-K*s)) < 1 := by
    rw [← mul_div_assoc,div_lt_iff₀ d]
    linarith only [v]
  have l : (∑ z, w z * bathMgf (q z) (F z) s) ≤ bathMgf w m (s/(1-K*s)) := by
    refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (x.nn z)
    rw [← log_le_log_iff ((y z).pos s) (exp_pos _),log_exp]
    have t := (y z).pressure u k
    rw [div_mul_eq_mul_div]
    rwa [e z,mul_div_assoc'] at t
  have b : 0 < ∑ z, w z * bathMgf (q z) (F z) s := by
    have g : ∃ z, 0 < w z := by
      by_contra! t
      have p := sum_nonpos (s:=univ) (fun z _ => t z)
      rw [x.norm] at p
      norm_num at p
    obtain ⟨z,h⟩ := g
    exact sum_pos' (fun z _ => mul_nonneg (x.nn z) ((y z).pos s).le)
      ⟨z,mem_univ _,mul_pos h ((y z).pos s)⟩
  refine (log_le_log b l).trans ((x.pressure (div_pos u d) a).trans_eq ?_)
  have r : 1-J*(s/(1-K*s)) = (1-(K+J)*s)/(1-K*s) := by
    rw [eq_div_iff d.ne',sub_mul,mul_assoc J,div_mul_cancel₀ _ d.ne']
    ring
  rw [r,div_div_eq_mul_div,← mul_div_assoc, mul_comm (∑ z, w z * m z) (1-K*s),
    ← mul_assoc,div_mul_cancel₀ _ d.ne',mul_div_assoc]

#print axioms Bath.pos
#print axioms Bath.deriv
#print axioms exp_diff_pos
#print axioms bath_skew
#print axioms Bath.jensen
#print axioms Bath.row
#print axioms Bath.entropy
#print axioms Bath.control
#print axioms Bath.pressure
#print axioms double_bath

end YMCS.Five.Exterior.Slab
