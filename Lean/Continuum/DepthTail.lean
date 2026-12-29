import DepthOrbit

/-! A one-sided finite-window test for uniqueness. The first sampling
hypothesis is restricted to exact quotients of powers. -/
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace YMCS.Depth

/-- The oscillation of the observable tends to zero at infinity. -/
def TailSmall (D : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ x y, T ≤ x → T ≤ y → |D x - D y| ≤ ε

/-- Arbitrarily long finite runs on which rises are small.
There is no condition on decreases. -/
def Runs (S : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ K J : ℕ, ∃ j, J ≤ j ∧
    ∀ i : ℕ, j ≤ i → i < j + K → S (i + 1) - S i ≤ ε

/-- Compare readings at quotients of powers to those on a single sequence. -/
def Shadow (l m : ℝ) (D : ℝ → ℝ) (S : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ i d : ℕ, T ≤ m^i/l^d →
    |D (m^i/l^d) - S i| ≤ ε

/-- Every sufficiently late reading is repeatedly approximated along S.
The waiting time can depend on the individual real argument. -/
def Returns (D : ℝ → ℝ) (S : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ x, T ≤ x → ∃ K J : ℕ, ∀ j : ℕ, J ≤ j →
    ∃ i : ℕ, j ≤ i ∧ i ≤ j + K ∧ |D x - S i| ≤ ε

variable {l m : ℝ} {D : ℝ → ℝ} {S : ℕ → ℝ}

theorem Shadow.returns (h : Shadow l m D S)
    (hl : 1 < l) (hm : 1 < m) (irr : Irrational (Real.log m / Real.log l))
    (right : ∀ x, 0 < x → ContinuousWithinAt D (Ioi x) x) : Returns D S := by
  intro ε e
  have e' : 0 < ε/2 := by positivity
  obtain ⟨T,g⟩ := h _ e'
  refine ⟨max T 1,fun x hx => ?_⟩
  have x0 := zero_lt_one.trans_le ((le_max_right _ _).trans hx)
  have u : ∀ᶠ z in 𝓝[>] x, dist (D z) (D x) < ε/2 :=
    (right x x0).tendsto.eventually (Metric.ball_mem_nhds _ e')
  obtain ⟨y,xy,f⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp u
  obtain ⟨K,J,b⟩ := power_hits hl hm irr x0 xy
  refine ⟨K,J,fun j hj => ?_⟩
  obtain ⟨i,d,u,v,w⟩ := b j hj
  have a : dist (D (m^i/l^d)) (D x) < ε/2 := f w
  rw [dist_comm,Real.dist_eq] at a
  have c := g i d (((le_max_left _ _).trans hx).trans w.1.le)
  refine ⟨i,u,v,?_⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add a.le c).trans (by linarith))

lemma sum_rises {a b : ℕ} {δ : ℝ} (p : a ≤ b)
    (s : ∀ i : ℕ, a ≤ i → i < b → S (i+1) - S i ≤ δ) :
    S b - S a ≤ (b-a : ℕ) * δ := by
  induction b, p using Nat.le_induction with
  | base => simp
  | succ b hp ih =>
    have v := ih fun i ai ib => s i ai (by omega)
    have w := s b hp (by omega)
    rw [show b + 1 - a = b - a + 1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [v,w]

/-- A long run visits the right neighborhood of y and then that of x.
The proof chooses its length after the two waiting times are known. -/
theorem Returns.tail (h : Returns D S) (r : Runs S) : TailSmall D := by
  intro ε e
  have e' : 0 < ε/3 := by positivity
  obtain ⟨T,g⟩ := h _ e'
  have upper (x y : ℝ) (hx : T ≤ x) (hy : T ≤ y) : D x - D y ≤ ε := by
    obtain ⟨K,J,a⟩ := g y hy
    obtain ⟨L,M,b⟩ := g x hx
    let n := K + L + 1
    let δ := (ε/3) / (n:ℝ)
    have np : 0 < n := Nat.succ_pos _
    have dp : 0 < δ := by unfold δ; positivity
    obtain ⟨j,jg,v⟩ := r _ dp n (max J M)
    obtain ⟨i,ji,ik,wi⟩ := a j ((le_max_left _ _).trans jg)
    obtain ⟨k,ik',kb,wk⟩ := b (j+K) (by omega)
    have ineq : k - i ≤ n := by dsimp [n]; omega
    have z := sum_rises (S := S) (δ := δ) (ik.trans ik')
      (fun u iu uk => v u (ji.trans iu) (by dsimp [n]; omega))
    have w : S k - S i ≤ ε/3 := calc
      _ ≤ (n:ℝ)*δ := z.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ineq) dp.le)
      _ = _ := mul_div_cancel₀ _ (by positivity)
    linarith only [w,(abs_le.mp wi).1,(abs_le.mp wk).2]
  exact ⟨T,fun x y a b => abs_sub_le_iff.mpr ⟨upper x y a b,upper y x b a⟩⟩

theorem Shadow.tail (h : Shadow l m D S) (r : Runs S)
    (hl : 1 < l) (hm : 1 < m) (irr : Irrational (Real.log m / Real.log l))
    (right : ∀ x, 0 < x → ContinuousWithinAt D (Ioi x) x) : TailSmall D :=
  (h.returns hl hm irr right).tail r

end YMCS.Depth
