import AspectWeight

/-!
# A summable increasing error pays for every Jensen deficit
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}

lemma telescope (u : ∀ n, X (n+1)+Y n ≤ X n + A n) (m : ℕ) :
    X m + ∑ i ∈ range m, Y i ≤ X 0 + ∑ i ∈ range m, A i := by
  induction m with
  | zero => simp
  | succ i h =>
    rw [sum_range_succ,sum_range_succ]
    linarith only [h,u i]

theorem bounded_sum (p : ∀ n, 0 ≤ X n) (q : ∀ n, 0 ≤ Y n) (r : ∀ n, 0 ≤ A n)
    (s : Summable A) (u : ∀ n, X (n+1)+Y n ≤ X n + A n) :
    Summable Y ∧ ∃ B : ℝ, ∀ n, X n ≤ B := by
  have v (n : ℕ) : X n + ∑ i ∈ range n, Y i ≤ X 0 + ∑' i, A i :=
    (telescope u n).trans (add_le_add le_rfl (s.sum_le_tsum _ (fun i _ => r i)))
  exact ⟨summable_of_sum_range_le q (fun n => (le_add_of_nonneg_left (p n)).trans (v n)),
    _,fun n => (le_add_of_nonneg_right (sum_nonneg fun i _ => q i)).trans (v n)⟩

def length (R : ℝ) (n : ℕ) : ℝ := 3^n*R
def ratio (n : ℕ) : ℝ := 12*2^n
def bill (P : Period → ℝ) (R : ℝ) (n : ℕ) := cost (box P (length R n)) (ratio n)
def series (P : Period → ℝ) (R : ℝ) := Summable (bill P R)

lemma long (p : 0 < R) (n : ℕ) : 0 < length R n := by unfold length; positivity

lemma tall (n : ℕ) : 12 ≤ ratio n :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

lemma later (R : ℝ) (n : ℕ) : length R (n+1) = 3*length R n := by
  rw [length,length,pow_succ',mul_assoc]

lemma twice (n : ℕ) : ratio (n+1) = 2*ratio n := by
  rw [ratio,ratio,pow_succ]
  ring

lemma grows (h : 0 < R) : Tendsto (length R) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3)).atTop_mul_const h

#print axioms telescope
#print axioms bounded_sum
#print axioms long
#print axioms tall
#print axioms later
#print axioms twice
#print axioms grows

end YMCS.Five.Exterior.Slab.AlongTime
