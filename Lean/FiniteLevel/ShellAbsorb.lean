import ShellCorrection
/-!
# Closing the finite-history feedback estimate with no depth loss
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Shell

variable {d l x y α F H A B K L R ε : ℝ} {n i j : ℕ}


variable {w b m : ℕ → ℝ}

theorem close (e : 1 ≤ l) (p : 0 < F) (a : 0 ≤ B) (c : 0 ≤ A)
    (f : 4*B*l^3 ≤ F) (o : ∀ j, 0 < w j) (g : ∀ j, w (j+1) ≤ l^3*w j)
    (y : ∀ j, 0 ≤ b j) (v : light l F B b m n)
    (u : ∀ j, j ≤ n → b j ≤ A*w j + transports l m n j) :
    (∀ j, j ≤ n → b j ≤ 2*A*w j) ∧
    (∀ j, transports l m n j ≤ (4*B*l^3*A) * scaled l F w j) := by
  obtain ⟨K,i,k,hi,q,h⟩ := maximum n o y
  have z := (correction e p a k o g h v i).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (small_rate e p f i) k) (o i).le)
  have small : K ≤ 2*A := by
    apply le_of_mul_le_mul_right _ (o i)
    linarith only [z,q,u i hi]
  have lim (j) (hj : j ≤ n) := (h j hj).trans (mul_le_mul_of_nonneg_right small (o j).le)
  refine ⟨lim,fun j => (correction e p a (by positivity) o g lim v j).trans_eq ?_⟩
  rw [scaled]
  ring

def single (d l F : ℝ) (i : ℕ) := (d * grid l F i)^3
def double (d l F : ℝ) (i : ℕ) := width (d * grid l F i)

lemma grid_pos (e : 1 ≤ l) (p : 0 < F) (i : ℕ) : 0 < grid l F i :=
  p.trans_le (floor p e i)

lemma single_pos (d₀ : 0 < d) (e : 1 ≤ l) (p : 0 < F) (i : ℕ) :
    0 < single d l F i := pow_pos (mul_pos d₀ (grid_pos e p i)) _

lemma double_pos (d₀ : 0 < d) (e : 1 ≤ l) (p : 0 < F) (i : ℕ) :
    0 < double d l F i := width_pos (mul_pos d₀ (grid_pos e p i))

lemma single_step (d l F : ℝ) (j : ℕ) : single d l F (j+1) = l^3 * single d l F j := by
  rw [single,single,grid_next,mul_left_comm d l,mul_pow]

lemma double_step (d₀ : 0 < d) (e : 1 ≤ l) (p : 0 < F) (j : ℕ) :
    double d l F (j+1) ≤ l * double d l F j := by
  rw [double,double,grid_next,mul_left_comm d l]
  exact dilate (mul_pos d₀ (grid_pos e p j)).le e

#print axioms close
#print axioms grid_pos
#print axioms single_pos
#print axioms double_pos
#print axioms single_step
#print axioms double_step

end YMCS.Marked.FiniteLevel.MixedUV.Shell
