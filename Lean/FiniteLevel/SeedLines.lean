import PowerGrowth
/-!
# Three positive moments on every line of the five-box mesh
Cyclic invariance and positive power sums follow from the signed Wilson
partition identities at finite cutoff. The common subtraction is linear in time.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox

open Torus.ShortTrace

def primed (F : Logs) (s : Shape3) := exp (F s - bulk F * vol s)
def CyclicLogs (F : Logs) :=
  ∀ t x y : ℕ, 0 < t → 0 < x → 0 < y → F (t,x,y) = F (y,t,x)
def PowerLines (F : Logs) :=
  ∀ x y : ℕ, 0 < x → 0 < y →
    ∃ w, Padded (fun t => primed F (t,x,y)) w

namespace Schedule
variable (B : Schedule) (l j : ℕ)

theorem rotation : CyclicLogs (B.logs l j) := by
  intro t x y a b c
  have p : 0 ≤ beta 1 (B.spacing j) := by
    have v := B.spacing_pos j
    unfold beta
    positivity
  rw [B.log_eq l j a,B.log_eq l j c,panelLog,panelLog,B.side_exact _ b,
    B.side_exact _ a,B.side_exact _ c]
  simpa only [normalized,mul_zero,sub_zero,Stress.leafLog] using
    (rearrange p (l:ℤ) 0 (t*B.count j) (x*B.count j) (y*B.count j))

def scaledWeights (x y i : ℕ) :=
  exp (-(bulk (B.logs l j)) * x * y) * B.eig l j x y i ^ B.count j

theorem line (x y : ℕ) :
    Padded (fun t => primed (B.logs l j) (t,x,y)) (B.scaledWeights l j x y) := by
  have a := (B.genuine l j x y).sampled (B.count_two j)
  refine ⟨fun i => mul_nonneg (exp_pos _).le (a.1 i),
    fun _ _ g => mul_le_mul_of_nonneg_left (a.2.1 g) (exp_pos _).le,?_⟩
  intro n h
  have c := (a.2.2 n h).mul_left (exp (-(bulk (B.logs l j)) * x * y)^n)
  simp only [scaledWeights,mul_pow,← exp_nat_mul]
  rw [primed,B.log_eq l j h]
  rw [← exp_nat_mul,← exp_add,Nat.mul_comm (B.count j) n] at c
  have z : (n:ℝ) * (-bulk (B.logs l j) * (x:ℝ) * y) +
      B.panelLog l j x y (n * B.count j) =
      B.panelLog l j x y (n * B.count j) - bulk (B.logs l j) * vol (n,x,y) := by
    simp only [vol]
    ring
  rw [z] at c
  exact c

theorem power_lines : PowerLines (B.logs l j) :=
  fun x y _ _ => ⟨_,B.line l j x y⟩

end Schedule

variable {F : Logs} {t x y : ℕ}

lemma primed_turn (c : CyclicLogs F) (p : 0 < t) (q : 0 < x) (s : 0 < y) :
    primed F (t,x,y) = primed F (y,t,x) := by
  unfold primed
  rw [c _ _ _ p q s]
  congr 2
  simp only [vol]
  ring

lemma error_turn (c : CyclicLogs F) (p : 0 < t) (q : 0 < x) (s : 0 < y) :
    errorAt F (t,x,y) = errorAt F (y,t,x) := by
  have z := exp_injective (primed_turn c p q s)
  unfold errorAt
  rw [z]


lemma moment_mid {Z w : ℕ → ℝ} (a : Padded Z w) (p : 0 < Z 1) :
    Z 2 ^ 2 ≤ Z 1 * Z 3 := by
  have v := (a.2.2 3 (by decide)).mul_left (Z 1 ^ 2)
  have u := (a.2.2 2 (by decide)).mul_left (2 * Z 1 * Z 2)
  have t := (Stress.padded_linear a).mul_left (Z 2 ^ 2)
  have h := (v.sub u).add t
  have b : 0 ≤ Z 1 ^ 2 * Z 3 - 2 * Z 1 * Z 2 * Z 2 + Z 2 ^ 2 * Z 1 := by
    rw [← h.tsum_eq]
    apply tsum_nonneg
    intro i
    nlinarith only [mul_nonneg (a.1 i) (sq_nonneg (Z 1*w i-Z 2))]
  apply le_of_mul_le_mul_left _ p
  linarith only [b]

lemma error_mid (a : PowerLines F) (p : 0 < x) (q : 0 < y) :
    2 * errorAt F (2,x,y) ≤ errorAt F (1,x,y) + errorAt F (3,x,y) := by
  obtain ⟨w,h⟩ := a _ _ p q
  have v := moment_mid h (exp_pos _)
  simp only [primed,← exp_add,sq,exp_le_exp] at v
  unfold errorAt
  linarith only [v]

#print axioms Schedule.rotation
#print axioms Schedule.line
#print axioms Schedule.power_lines
#print axioms primed_turn
#print axioms error_turn
#print axioms moment_mid
#print axioms error_mid

end FiveBox
end YMCS.Marked.FiniteLevel
