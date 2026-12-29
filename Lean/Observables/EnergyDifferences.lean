import EnergyForm

/-!
# Bounded positive translation forms are closed under forward differences
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate NNReal
namespace YMCS.Marked.InfiniteBox.Doubling

variable {K M : Table} {i j a b p q n l r : ℕ} {c C B μ : ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {h k : ι → ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : CommonTime.Flow E} {φ : StateWord → E} {s t : ℝ≥0} {x y : E}

lemma falls {g : ℕ → ℝ} (v : ∀ n, g n ≤ C)
    (w : ∀ n, 2*g (n+1) ≤ g (n+2)+g n) : g 1 ≤ g 0 := by
  by_contra! t
  have a (n : ℕ) : g 1 - g 0 ≤ g (n+1)-g n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => linarith only [ih,w n]
  have b (n : ℕ) : g 0 + n * (g 1 - g 0) ≤ g n := by
    induction n with
    | zero => simp
    | succ n ih => push_cast; linarith only [ih,a n]
  obtain ⟨m,f⟩ := exists_nat_gt ((C-g 0)/(g 1-g 0))
  rw [div_lt_iff₀ (sub_pos.mpr t)] at f
  linarith only [f,b m,v m]

lemma Positive.decrease (d : Positive K) (y : Bounded K) (u : ι → ℝ) (h k : ι → ℕ)
    (i j a b : ℕ) : test K u h k (i+a) (j+b) ≤ test K u h k i j := by
  obtain ⟨C,w⟩ := y.test u h k
  let g := fun n : ℕ => test K u h k (i+n*a) (j+n*b)
  have m (n : ℕ) : g n ≤ C := (le_abs_self _).trans (w _ _)
  have l (n : ℕ) : 2*g (n+1) ≤ g (n+2)+g n := by
    have e := d.compare u h k a b 0 0 (i+n*a) (j+n*b)
    rw [show n+2=n+1+1 by omega]
    simpa only [g,Nat.add_mul,one_mul,add_zero,add_assoc] using e
  simpa [g] using falls m l

def drop (a b : ℕ) (K : Table) : Table := fun i j => K i j-K (i+a) (j+b)

lemma test_drop (K : Table) (a b : ℕ) (u : ι → ℝ) (h k : ι → ℕ) (i j : ℕ) :
    test (drop a b K) u h k i j =
    test K u h k i j - test K u h k (i+a) (j+b) := by
  unfold test drop
  simp only [mul_sub,sum_sub_distrib,add_left_comm,add_comm]

lemma Positive.drop (d : Positive K) (y : Bounded K) (a b : ℕ) : Positive (Doubling.drop a b K) := by
  intro ι _ u h k i j
  rw [test_drop]
  exact sub_nonneg.mpr (d.decrease y u h k i j a b)

lemma Bounded.drop (d : Bounded K) (a b : ℕ) : Bounded (Doubling.drop a b K) := by
  obtain ⟨C,y⟩ := d
  exact ⟨C+C,fun i j => (abs_sub _ _).trans (add_le_add (y i j) (y _ _))⟩

#print axioms falls
#print axioms Positive.decrease
#print axioms test_drop
#print axioms Positive.drop
#print axioms Bounded.drop

end YMCS.Marked.InfiniteBox.Doubling
