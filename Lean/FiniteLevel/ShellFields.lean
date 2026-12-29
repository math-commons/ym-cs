import ShellAbsorb
/-!
# One-label and connected two-label estimates from the unrolled stationary arcs
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Shell

variable {d l x y α F H A B K L R ε : ℝ} {n i j : ℕ}


variable {s b m t : ℕ → ℝ}

lemma widen (e : 1 ≤ l) (h : 0 ≤ x) (r : ℕ) : l*x ≤ l^(r+1)*x := by
  apply mul_le_mul_of_nonneg_right _ h
  rw [pow_succ]
  exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ e)

lemma double_grows (d₀ : 0 < d) (e : 1 ≤ l) (p : 0 < F) : grows l (double d l F) :=
  fun j => (double_step d₀ e p j).trans (widen e (double_pos d₀ e p j).le 1)

theorem one_label (d₀ : 0 < d) (e : 1 ≤ l) (p : 0 < F) (a : 0 ≤ B) (c : 0 ≤ A)
    (f : 4*B*l^3 ≤ F) (y : ∀ j, 0 ≤ b j) (v : light l F B b m n)
    (u : ∀ j, j ≤ n → b j ≤ A*single d l F j + transports l m n j) :
    (∀ j, j ≤ n → b j ≤ 2*A*single d l F j) ∧
    (∀ j, transports l m n j ≤ (4*B*l^3*A) * scaled l F (single d l F) j) :=
  close e p a c f (single_pos d₀ e p) (fun j => (single_step d l F j).le) y v u

def combine (B A l α : ℝ) := B*(2*A)^2*l^6*spare α

lemma combine_nn (a : 0 ≤ B) (e : 1 ≤ l) (r : 0 < α) :
    0 ≤ combine B A l α := by
  unfold combine
  have := spare_pos r
  have : 0 < l := by linarith
  positivity

lemma merged (d₀ : 0 < d) (e : 1 ≤ l) (p : 0 < F) (a : 0 ≤ B) (c : 0 ≤ A)
    (r : 0 < α) (y : ∀ j, 0 ≤ s j) (z : ∀ j, j ≤ n → s j ≤ 2*A*single d l F j)
    (u : ∀ j, j < n → t j ≤ B*exp (-(α*(d*grid l F j)))*s (j+1)*s (j+1))
    (j : ℕ) (q : j < n) : t j ≤ combine B A l α * double d l F j := by
  have v := z (j+1) q
  rw [single,grid_next,mul_left_comm d l] at v
  exact (u j q).trans (merge (mul_pos d₀ (grid_pos e p j)).le r
    (zero_le_one.trans e) (by positivity) a (y _) v v)

theorem two_labels (d₀ : 0 < d) (e : 1 ≤ l) (p : 0 < F) (a : 0 ≤ B) (c : 0 ≤ A)
    (f : 4*B*l^3 ≤ F) (y : ∀ j, 0 ≤ b j) (v : light l F B b m n)
    (t₀ : ∀ j, j < n → t j ≤ A*double d l F j)
    (u : ∀ j, j ≤ n → b j ≤ transports l t n j + transports l m n j) :
    (∀ j, j ≤ n → b j ≤ 4*A*double d l F j) ∧
    (∀ j, transports l m n j ≤ (8*B*l^3*A) * scaled l F (double d l F) j) := by
  have o := double_pos d₀ e p
  have g (j) := (double_step d₀ e p j).trans (widen e (o j).le 2)
  have v₁ (j) (hj : j ≤ n) :=
    (u j hj).trans (add_le_add_left (arc_bound (double_grows d₀ e p)
      (zero_lt_one.trans_le e) c (o j).le t₀) _)
  have h := close e p a (by positivity : 0 ≤ 2*A) f o g y v v₁
  rw [show 2*(2*A) = 4*A by ring,show 4*B*l^3*(2*A) = 8*B*l^3*A by ring] at h
  exact h

#print axioms widen
#print axioms double_grows
#print axioms one_label
#print axioms combine_nn
#print axioms merged
#print axioms two_labels

end YMCS.Marked.FiniteLevel.MixedUV.Shell
