import CrossWindow

/-!
# Positive Newton expansion about the symmetry plane

A translated insertion has a Hankel pairing. Taking a central second
difference of its reflected square gives the reflected square of
another insertion. On a symmetric interval this proves positivity
of every forward difference on the increasing side.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut


variable {N : Shape} {m n j : ℕ} {β : ℝ}

/-- The sign convention is forward minus present. -/
def advance (f : ℤ → ℝ) (t : ℤ) := f (t+1) - f t

def jet (f : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => f
  | j+1 => jet (advance f) j

lemma jet_local {f g : ℤ → ℝ} (j : ℕ) (u : ℤ)
    (h : ∀ t, u ≤ t → t ≤ u+j → f t = g t) : jet f j u = jet g j u := by
  induction j generalizing f g with
  | zero => exact h _ le_rfl (by simp)
  | succ j ih =>
    rw [jet,jet]
    apply ih
    intro t a b
    rw [advance,advance,h t a (by omega),h (t+1) (by omega) (by omega)]

lemma jet_shift (f : ℤ → ℝ) (j : ℕ) (s t : ℤ) :
    jet (fun u => f (u+s)) j t = jet f j (t+s) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    have v : advance (fun u => f (u+s)) = (fun u => advance f (u+s)) := by
      funext u
      rw [advance,advance,add_right_comm]
    rw [jet,jet,v,ih]

def central (f : ℤ → ℝ) (t : ℤ) := f (t-1) + f (t+1) - 2*f t

lemma jet_two (f : ℤ → ℝ) (j : ℕ) (t : ℤ) :
    jet f (j+2) t = jet (central f) j (t+1) := by
  have h : advance (advance f) = fun u => central f (u+1) := by
    funext u
    simp only [advance,central,add_sub_cancel_right]
    ring
  rw [jet,jet,h,jet_shift]

/-- The radius includes the two endpoints. -/
def SymmetricAt (f : ℤ → ℝ) (c : ℤ) (m : ℕ) :=
  ∀ i : ℕ, i ≤ m → f (c-i) = f (c+i)

lemma SymmetricAt.next {f : ℤ → ℝ} {c : ℤ} (a : SymmetricAt f c (m+1)) :
    SymmetricAt (central f) c m := by
  intro i b
  cases i with
  | zero => simp
  | succ i =>
    have l := a i (by omega)
    have u := a (i+2) (by omega)
    rw [central,central,show c-↑(i+1:ℕ)-1 = c-↑(i+2:ℕ) by omega,
      show c-↑(i+1:ℕ)+1 = c-i by omega,show c+↑(i+1:ℕ)-1 = c+i by omega,
      show c+↑(i+1:ℕ)+1 = c+↑(i+2:ℕ) by omega,l,u,a (i+1) (by omega),add_comm]

def changePath (A : Path N) : Path N where
  atTime t U := A.atTime (t-1) U - A.atTime (t+1) U
  cont t := (A.cont _).sub (A.cont _)
  cov t s U := by
    rw [A.cov,A.cov,show t-1+s=t+s-1 by omega,show t+1+s=t+s+1 by omega]

lemma changePath_eq (A : Path N) (β : ℝ) (k : ℤ) :
    (changePath A).valAt β k = central (A.valAt β k) := by
  funext u
  rw [central,A.midpoint]
  rfl

variable {r : ℕ} {e : Cut N r}

lemma changePath_safe (A : Path N) (c : ℤ) (h : A.Safe e c (↑(m+1:ℕ))) :
    (changePath A).Safe e c m := by
  intro t a b
  exact (h (t-1) (by omega) (by omega)).sub (h (t+1) (by omega) (by omega))

lemma first_increase (A : Path N) (b : 0 ≤ β) (k : ℤ) (c : ℤ) (h : A.Safe e c m)
    (s : SymmetricAt (A.valAt β k) c m) (i : ℕ) (v : i+1 ≤ m) :
    0 ≤ advance (A.valAt β k) (c+i) := by
  induction i with
  | zero =>
    have q := A.convex b k c 1 (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
    have t := s 1 v
    simp only [Nat.cast_zero,add_zero,advance,Nat.cast_one] at t ⊢
    linarith
  | succ i ih =>
    have q := A.convex b k (c+↑(i+1:ℕ)) 1 (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
    rw [show c+↑(i+1:ℕ)-1 = c+i by omega] at q
    have l := ih (by omega)
    rw [advance,show c+i+1 = c+↑(i+1:ℕ) by omega] at l
    rw [advance]
    linarith

theorem jet_pos (A : Path N) (b : 0 ≤ β) (k : ℤ) (c : ℤ) (h : A.Safe e c m)
    (s : SymmetricAt (A.valAt β k) c m) (i j : ℕ) (v : i+j ≤ m) :
    0 ≤ jet (A.valAt β k) j (c+i) := by
  induction j using Nat.strong_induction_on generalizing A i m with
  | h j ih =>
    match j with
    | 0 => exact (Complex.nonneg_iff.mp ((h (c+i) (by omega) (by omega)).pos b k)).1
    | 1 => exact first_increase A b k c h s i v
    | j+2 =>
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      rw [jet_two,← changePath_eq,show c+i+1=c+↑(i+1:ℕ) by omega]
      exact ih j (by omega) _ (changePath_safe A c h)
        (by rw [changePath_eq]; exact s.next) (i+1) (by omega)


/-- Terms of the Newton expansion to the right from c. -/
def addend (f : ℤ → ℝ) (c : ℤ) (n j : ℕ) := (n.choose j : ℝ) * jet f j c

def partialSum (f : ℤ → ℝ) (c : ℤ) (n d : ℕ) :=
  ∑ j ∈ range d, addend f c n j

lemma partial_pascal (f : ℤ → ℝ) (c : ℤ) (n d : ℕ) :
    partialSum f c (n+1) (d+1) = partialSum f c n (d+1) + partialSum (advance f) c n d := by
  unfold partialSum
  rw [sum_range_succ',sum_range_succ' (addend f c n),add_right_comm,← sum_add_distrib]
  simp only [addend,Nat.choose_succ_succ',Nat.cast_add,Nat.choose_zero_right,Nat.cast_one,
    one_mul,jet]
  apply congrArg (· + f c)
  exact sum_congr rfl fun i _ => by ring

lemma partial_full (f : ℤ → ℝ) (c : ℤ) (n d : ℕ) (h : n < d) :
    partialSum f c n d = f (c+n) := by
  induction n generalizing d f with
  | zero =>
    cases d with
    | zero => omega
    | succ d =>
      rw [partialSum,sum_range_succ']
      simp [addend,jet]
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [partial_pascal,ih f _ (by omega),ih (advance f) _ (by omega),advance,
        show c+↑(n+1:ℕ) = c+n+1 by omega]
      ring

lemma scaled_choose (h : 3*n ≤ 2*m) (j : ℕ) :
    (3/2:ℝ)^j * n.choose j ≤ m.choose j := by
  have g (i : ℕ) : 3^i * n.descFactorial i ≤ 2^i * m.descFactorial i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ',pow_succ',
        mul_mul_mul_comm,mul_mul_mul_comm 2]
      exact Nat.mul_le_mul (by omega) ih
  have v := g j
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm,mul_left_comm (2^j)] at v
  have q := Nat.le_of_mul_le_mul_left v (Nat.factorial_pos j)
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < 2^j),mul_comm _ (2^j)]
  exact_mod_cast q


def AbsoluteAt (f : ℤ → ℝ) (c : ℤ) (m : ℕ) :=
  ∀ j : ℕ, j ≤ m → 0 ≤ jet f j c

theorem absolute_path (A : Path N) (b : 0 ≤ β) (k : ℤ) (c : ℤ) (h : A.Safe e c m)
    (s : SymmetricAt (A.valAt β k) c m) : AbsoluteAt (A.valAt β k) c m := by
  intro i q
  simpa only [Nat.cast_zero,add_zero] using jet_pos A b k c h s 0 i (by omega)

variable {f : ℤ → ℝ} {c : ℤ}

lemma AbsoluteAt.nonneg (b : AbsoluteAt f c m) (z : n ≤ m) (j : ℕ) :
    0 ≤ addend f c n j := by
  by_cases u : j ≤ n
  · exact mul_nonneg (by positivity) (b _ (u.trans z))
  simp [addend,Nat.choose_eq_zero_of_lt (not_le.mp u)]

lemma AbsoluteAt.mono (b : AbsoluteAt f c m) (z : n ≤ m) {d t : ℕ} (s : d ≤ t) :
    partialSum f c n d ≤ partialSum f c n t :=
  sum_le_sum_of_subset_of_nonneg (range_mono s) (fun j _ _ => b.nonneg z j)

lemma AbsoluteAt.upper (b : AbsoluteAt f c m) (z : n ≤ m) (d : ℕ) :
    partialSum f c n d ≤ f (c+n) := by
  exact (b.mono z (Nat.le_max_left d (n+1))).trans_eq
    (partial_full f _ _ _ (by omega))

lemma AbsoluteAt.single (b : AbsoluteAt f c m) (z : n ≤ m) {j d : ℕ} (s : j < d) :
    addend f c n j ≤ partialSum f c n d :=
  single_le_sum (fun i _ => b.nonneg z i) (mem_range.mpr s)

lemma AbsoluteAt.compare (b : AbsoluteAt f c m) (z : 3*n ≤ 2*m) (j : ℕ) :
    (3/2:ℝ)^j * addend f c n j ≤ addend f c m j := by
  by_cases u : j ≤ m
  · rw [addend,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (scaled_choose z j) (b j u)
  simp only [addend,Nat.choose_eq_zero_of_lt (show n < j by omega),
    Nat.choose_eq_zero_of_lt (show m < j by omega),Nat.cast_zero,zero_mul,mul_zero,le_refl]

theorem AbsoluteAt.single_bound (b : AbsoluteAt f c m) (z : 3*n ≤ 2*m) (j : ℕ) :
    (3/2:ℝ)^j * addend f c n j ≤ f (c+m) :=
  (b.compare z j).trans ((b.single le_rfl (Nat.lt_succ_self j)).trans (b.upper le_rfl (j+1)))

/-- For any depth, including zero or a depth beyond n, the remainder
is positive and has a geometric majorant from one larger reading. -/
theorem AbsoluteAt.remainder (b : AbsoluteAt f c m) (z : 3*n ≤ 2*m) (d : ℕ) :
    0 ≤ f (c+n) - partialSum f c n d ∧
    (3/2:ℝ)^d * (f (c+n) - partialSum f c n d) ≤ f (c+m) := by
  refine ⟨sub_nonneg.mpr (b.upper (by omega) d),?_⟩
  let t := max d (n+1)
  let R := range t \ range d
  have w : range d ⊆ range t := range_mono (le_max_left _ _)
  have u : f (c+n) - partialSum f c n d = ∑ j ∈ R, addend f c n j := by
    rw [← partial_full f c n t (by unfold t; omega),partialSum,partialSum]
    exact (sum_sdiff_eq_sub w).symm
  have q : (∑ j ∈ R, addend f c m j) ≤ partialSum f c m t :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun j _ _ => b.nonneg le_rfl j)
  rw [u,Finset.mul_sum]
  refine le_trans (sum_le_sum ?_) (q.trans (b.upper le_rfl _))
  intro j h
  have v := (mem_sdiff.mp h).2
  rw [mem_range] at v
  exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) (le_of_not_gt v))
    (b.nonneg (by omega) j)) (b.compare z j)


/-- Depth for controlling a quantity allowed to grow like a to the
negative b. The extra s powers specify the absolute error. -/
def logDepth (b s : ℕ) (a : ℝ) :=
  2 * (Nat.log 2 ⌊a⁻¹⌋₊ + 1) * (b+s)

lemma depth_cost (b s : ℕ) {a : ℝ} (v : 0 < a) :
    1 ≤ (3/2:ℝ)^(logDepth b s a) * a^(b+s) := by
  let i := Nat.log 2 ⌊a⁻¹⌋₊ + 1
  have g : ⌊a⁻¹⌋₊ < 2^i := Nat.lt_pow_succ_log_self (by decide) _
  have h : a⁻¹ ≤ (2:ℝ)^i := by
    apply le_of_lt
    rw [← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_pow]
    exact (Nat.floor_lt (inv_pos.mpr v).le).mp g
  have t : a⁻¹ ≤ ((3/2:ℝ)^2)^i := h.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  rw [logDepth,pow_mul,pow_mul,← mul_pow]
  exact one_le_pow₀ ((div_le_iff₀ v).mp (by rw [one_div]; exact t))

theorem AbsoluteAt.log_remainder (h : AbsoluteAt f c m) (z : 3*n ≤ 2*m)
    (b s : ℕ) {C a : ℝ} (v : 0 < a) (y : a^b * f (c+m) ≤ C) :
    0 ≤ f (c+n) - partialSum f c n (logDepth b s a) ∧
    f (c+n) - partialSum f c n (logDepth b s a) ≤ C * a^s := by
  let u := f (c+n) - partialSum f c n (logDepth b s a)
  obtain ⟨l,r⟩ := h.remainder z (logDepth b s a)
  refine ⟨l,?_⟩
  calc
    u ≤ u * ((3/2:ℝ)^(logDepth b s a) * a^(b+s)) := le_mul_of_one_le_right l (depth_cost b s v)
    _ = a^b * ((3/2:ℝ)^(logDepth b s a) * u) * a^s := by rw [pow_add]; ring
    _ ≤ C * a^s := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ a^b)).trans y) (by positivity)

end YMCS.Marked.XJ.Match.Cross.Gram.Board
