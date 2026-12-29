import FusionSpectrum

/-!
# Polynomial tests for a pair of commuting time shifts
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate NNReal
namespace YMCS.Marked.InfiniteBox.Doubling

abbrev Table := ℕ → ℕ → ℝ
variable {K M : Table} {i j a b p q n l r : ℕ} {c C B μ : ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {h k : ι → ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : CommonTime.Flow E} {φ : StateWord → E} {s t : ℝ≥0} {x y : E}

def test (K : Table) (u : ι → ℝ) (h k : ι → ℕ) (i j : ℕ) :=
  ∑ v : ι, ∑ w : ι, u v * u w * K (i + h v + h w) (j + k v + k w)

def Positive (K : Table) :=
  ∀ {ι : Type} [Fintype ι] (u : ι → ℝ) (h k : ι → ℕ) (i j : ℕ), 0 ≤ test K u h k i j

def Bounded (K : Table) := ∃ C, ∀ i j, |K i j| ≤ C

lemma Positive.nn (v : Positive K) (i j : ℕ) : 0 ≤ K i j := by
  simpa [test] using v (fun _ : Unit => 1) (fun _ => 0) (fun _ => 0) i j

lemma Bounded.test (w : Bounded K) (u : ι → ℝ) (h k : ι → ℕ) :
    Bounded (Doubling.test K u h k) := by
  obtain ⟨C,m⟩ := w
  refine ⟨∑ v : ι, ∑ z : ι, |u v * u z| * C,fun i j => ?_⟩
  unfold Doubling.test
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (m _ _) (abs_nonneg _)

def doubleIndex (h : ι → ℕ) (a p : ℕ) (w : ι × Bool) :=
  h w.1 + if w.2 then a else p

def alternate (u : ι → ℝ) (w : ι × Bool) := if w.2 then u w.1 else -u w.1

lemma expanded (K : Table) (u : ι → ℝ) (h k : ι → ℕ) (a b p q i j : ℕ) :
    test K (alternate u) (doubleIndex h a p) (doubleIndex k b q) i j =
      test K u h k (i+a+a) (j+b+b) - test K u h k (i+a+p) (j+b+q) -
        test K u h k (i+a+p) (j+b+q) + test K u h k (i+p+p) (j+q+q) := by
  unfold test
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,alternate,doubleIndex,
    Bool.false_eq_true,↓reduceIte]
  simp only [← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [add_assoc,add_comm,add_left_comm]
  ring

theorem Positive.compare (v : Positive K) (u : ι → ℝ) (h k : ι → ℕ) (a b p q i j : ℕ) :
    2 * test K u h k (i+a+p) (j+b+q) ≤
      test K u h k (i+a+a) (j+b+b) + test K u h k (i+p+p) (j+q+q) := by
  have w := v (alternate u) (doubleIndex h a p) (doubleIndex k b q) i j
  rw [expanded] at w
  linarith

#print axioms Positive.nn
#print axioms Bounded.test
#print axioms expanded
#print axioms Positive.compare

end YMCS.Marked.InfiniteBox.Doubling
