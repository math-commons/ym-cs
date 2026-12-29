import AspectClover

/-!
# Consecutive pressure drops recover the bulk price without an external normalization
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
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

def fall (X : ℕ → ℝ) (i : ℕ) := X i - X (i+1)
def drop (R : ℝ) (X : ℕ → ℝ) (i : ℕ) := fall X i * length R i ^ 3
def error (R : ℝ) (X : ℕ → ℝ) (z : ℝ) (i : ℕ) := (X i-z)*length R i ^ 3

lemma longer (p : 0 < R) : Monotone (length R) :=
  monotone_nat_of_le_succ fun n => by rw [later]; linarith only [long p n]

lemma drop_nn (p : 0 < R) (a : Antitone X) (i : ℕ) : 0 ≤ drop R X i :=
  mul_nonneg (sub_nonneg.mpr (a (Nat.le_succ i))) (pow_nonneg (long p i).le _)

lemma fall_bound (p : 0 < R) (a : Antitone X) (h : n ≤ d) :
    fall X d ≤ drop R X d / length R n ^ 3 := by
  rw [le_div_iff₀ (pow_pos (long p n) _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (long p n).le (longer p h) _)
    (sub_nonneg.mpr (a (Nat.le_succ d)))

theorem fall_limit (p : 0 < R) (a : Antitone X) (s : Summable (drop R X)) :
    ∃ z, Tendsto X atTop (𝓝 z) ∧ ∀ n, error R X z n ≤ ∑' i, drop R X i := by
  have t : Summable (fall X) := Summable.of_nonneg_of_le
    (fun i => sub_nonneg.mpr (a (Nat.le_succ i))) (fun i => fall_bound p a (Nat.zero_le i))
    (s.div_const (length R 0 ^ 3))
  let z := X 0 - ∑' i, fall X i
  have b : Tendsto X atTop (𝓝 z) := by
    refine (t.tendsto_sum_tsum_nat.const_sub (X 0)).congr fun n => ?_
    simp only [fall,sum_range_sub',sub_sub_cancel]
  refine ⟨z,b,fun n => ?_⟩
  have j := (summable_nat_add_iff n).mpr s
  have y := (summable_nat_add_iff n).mpr t
  have e := y.tsum_le_tsum (fun i => fall_bound p a (Nat.le_add_left n i))
    (j.div_const (length R n ^ 3))
  rw [tsum_div_const,le_div_iff₀ (pow_pos (long p n) _)] at e
  have m := t.sum_add_tsum_nat_add n
  rw [show ∑ i ∈ range n, fall X i = X 0-X n from sum_range_sub' X n] at m
  rw [error,show X n-z = ∑' i, fall X (i+n) by unfold z;linarith only [m]]
  refine e.trans ?_
  rw [← s.sum_add_tsum_nat_add n]
  exact le_add_of_nonneg_left (sum_nonneg fun i _ => drop_nn p a i)

#print axioms longer
#print axioms drop_nn
#print axioms fall_bound
#print axioms fall_limit

end YMCS.Five.Exterior.Slab.AlongTime
