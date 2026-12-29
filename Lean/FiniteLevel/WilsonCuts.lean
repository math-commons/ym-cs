import HalfCut
import StripDouble
/-!
# What is still required of the Wilson quotient
The ordinary transposition, tilted exchange and a moment law on the third
cut are hypotheses. Cyclic symmetry is already supplied by the regulator.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

theorem sampled_spectator {Z : ℕ → ℝ} (a : Torus.ShortTrace.Moments Z)
    {m t : ℕ} (p : 0 < m) (q : 0 < t) {d : ℝ} (u : 0 < d) :
    Spectator (fun n => Z ((m+n)*t) / d^(m+n)) := by
  obtain ⟨A,h,v⟩ := a
  apply Spectator.limit (A:=fun j n => A j ((m+n)*t) / d^(m+n)) _
    (fun n => (v _ (Nat.mul_pos (by omega) q)).div_const _)
  apply Eventually.of_forall
  intro j
  obtain ⟨w,b⟩ := (h j).padded
  have nn (i : ℕ) := div_nonneg (pow_nonneg (b.1 i) t) u.le
  refine spectral (c:=fun i => (w i ^ t / d)^m) (z:=fun i => w i ^ t / d)
    (fun i => pow_nonneg (nn i) _) nn ?_
  intro n
  simp_rw [← pow_add,div_pow,← pow_mul,Nat.mul_comm t (m+n)]
  exact (b.2.2 _ (Nat.mul_pos (by omega) q)).div_const _

namespace Schedule
variable {B : Schedule} {l j r t m x y : ℕ} {U : Modes}

structure Cuts (B : Schedule) (l j : ℕ) (U : Modes) : Prop where
  swap : ∀ t x y, 0 < t → 0 < x → 0 < y →
    primed (B.logs l j) (t,x,y) = primed (B.logs l j) (t,y,x)
  half : ∀ t x y, 0 < t → 0 < x → 0 < y →
    B.shift l j U t (2*x) y = B.shift l j U x (2*t) y
  spectator : ∀ t y, 0 < t → 0 < y → Even y →
    Torus.ShortTrace.Moments (fun x => B.shift l j U t y x)

lemma Cuts.exchange (v : B.Cuts l j U) : B.Exchange l j U :=
  fun x y p q => v.half 1 x y one_pos p q

lemma Cuts.transpose (v : B.Cuts l j U) (p : 0 < t) (q : 0 < x) (a : 0 < y) :
    primed (B.logs l j) (t,x,y) = primed (B.logs l j) (x,t,y) := by
  rw [v.swap t x y p q a,primed_turn (B.rotation l j) p a q]

def peak (B : Schedule) (l j t x y : ℕ) := B.scaledWeights l j x y 0 ^ t

lemma peak_pos (B : Schedule) (l j t x y : ℕ) : 0 < B.peak l j t x y :=
  pow_pos (mul_pos (exp_pos _) (pow_pos (B.genuine l j x y).top _)) _

lemma scale_eq (B : Schedule) (l j t x y i : ℕ) :
    B.scaledWeights l j x y i ^ t = B.peak l j t x y * B.weights l j t x y i := by
  have q := B.weight_power l j t 1 x y i
  rw [mul_one,relative] at q
  rw [← q,div_pow]
  exact (mul_div_cancel₀ _ (B.peak_pos l j t x y).ne').symm

lemma trace_scaled (p : 0 < t) (q : 0 < m) (B : Schedule) (l j x y : ℕ) :
    primed (B.logs l j) (m*t,x,y) =
      B.peak l j t x y ^ m * moments (B.weights l j t x y) m := by
  refine ((B.line l j x y).2.2 _ (Nat.mul_pos q p)).tsum_eq.symm.trans ?_
  simp_rw [B.scale_eq]
  rw [show B.peak l j (m*t) x y = B.peak l j t x y ^ m by unfold peak; rw [Nat.mul_comm m t,pow_mul]]
  rw [tsum_mul_left,moments]
  simp_rw [weight_power]

lemma odd_scaled (B : Schedule) (l j : ℕ) (U : Modes) (t x y : ℕ) :
    B.oddSum l j U t x y = B.peak l j t x y * B.oddAt l j U t x y := by
  rw [oddSum,portion,oddAt,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  by_cases w : i ∈ U x y
  · rw [Set.indicator_of_mem w,Set.indicator_of_mem w,B.scale_eq]
  rw [Set.indicator_of_notMem w,Set.indicator_of_notMem w,mul_zero]

end Schedule

#print axioms sampled_spectator
#print axioms Schedule.Cuts.exchange
#print axioms Schedule.Cuts.transpose
#print axioms Schedule.peak_pos
#print axioms Schedule.scale_eq
#print axioms Schedule.trace_scaled
#print axioms Schedule.odd_scaled

end FiveBox
end YMCS.Marked.FiniteLevel
