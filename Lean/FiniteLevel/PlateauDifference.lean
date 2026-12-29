import PlateauPairs
/-!
# Forward differences on arbitrary real grids
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
def jump (h : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f x
  | n+1, x => jump h f n (x+h) - jump h f n x

lemma jump_sub (h : ℝ) (f g : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    jump h (fun z => f z - g z) n x = jump h f n x - jump h g n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [jump,ih]
    ring

lemma jump_comm (h s : ℝ) (q : ℝ → ℝ → ℝ) (n m : ℕ) (x y : ℝ) :
    jump h (fun z => jump s (q z) m y) n x =
      jump s (fun z => jump h (fun a => q a z) n x) m y := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [jump,ih,ih]
    simp only [jump,jump_sub]

lemma initial (a : ∀ i : ℕ, i ≤ n → |f (x+i*h)| ≤ ε) :
    |jump h f n x| ≤ 2^n * ε := by
  induction n generalizing x with
  | zero => simpa [jump] using a 0 le_rfl
  | succ n ih =>
    have u : |jump h f n (x+h)| ≤ 2^n * ε := by
      apply ih
      intro i hi
      have z := a (i+1) (Nat.succ_le_succ hi)
      rw [show x+h+i*h = x+((i+1:ℕ):ℝ)*h by push_cast;ring]
      exact z
    have v := ih (x:=x) fun i hi => a i (hi.trans (Nat.le_succ _))
    rw [jump,pow_succ]
    exact (abs_sub _ _).trans (by linarith only [u,v])

lemma grid_push (p : 0 ≤ ε)
    (a : ∀ i : ℕ, i ≤ n → |f (x+i*h)| ≤ ε)
    (m : ℕ) (b : ∀ j : ℕ, j ≤ m → |jump h f n (x+j*h)| ≤ 2^n * ε) :
    ∀ i ≤ n, |jump h f i (x+m*h)| ≤ 2^i * 3^m * ε := by
  induction m with
  | zero =>
    intro i hi
    simpa using initial (n:=i) (x:=x) (h:=h) (f:=f) fun j hj => a j (hj.trans hi)
  | succ m ih =>
    intro i hi
    rcases hi.eq_or_lt with rfl | hlt
    · exact (b _ le_rfl).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))) p)
    have step := ih (fun j hj => b j (hj.trans (Nat.le_succ _)))
    have c := step (i+1) hlt
    have d := step i hlt.le
    rw [jump] at c
    rw [show x+((m+1:ℕ):ℝ)*h = x+m*h+h by push_cast;ring,pow_succ (3:ℝ)]
    rw [pow_succ (2:ℝ)] at c
    obtain ⟨d₁,d₂⟩ := abs_le.mp d
    obtain ⟨c₁,c₂⟩ := abs_le.mp c
    rw [abs_le]
    constructor <;> linarith only [c₁,c₂,d₁,d₂]

theorem grid_extend (p : 0 ≤ ε)
    (a : ∀ i : ℕ, i ≤ n → |f (x+i*h)| ≤ ε)
    (m : ℕ) (b : ∀ j : ℕ, j ≤ m → |jump h f n (x+j*h)| ≤ 2^n * ε) :
    |f (x+m*h)| ≤ 3^m * ε := by
  simpa [jump] using grid_push p a m b 0 (Nat.zero_le _)

#print axioms jump_sub
#print axioms jump_comm
#print axioms initial
#print axioms grid_push
#print axioms grid_extend
end YMCS.Marked.FiniteLevel.Plateau
