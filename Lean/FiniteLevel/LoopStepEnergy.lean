import LoopStepBends
/-!
# A sum of translated arcs pays only the largest dyadic increment seen so far
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Band

structure Price (d : ℕ → ℝ) (j : ℕ) (V : ℝ) : Prop where
  nn : 0 ≤ V
  start : d 1-d 0 ≤ V
  steps : ∀ i < j, d (2^(i+1)) - d (2^i) ≤ V

variable {d : ℕ → ℝ} {N j : ℕ} {V : ℝ}

lemma Price.monotone (h : Price d j V) {i : ℕ} (p : i ≤ j) : Price d i V :=
  ⟨h.nn,h.start,fun r a => h.steps r (a.trans_le p)⟩

lemma Price.order (h : Price d j V) (g : Bends d N) (r : 2^j ≤ N) :
    lag d (2^j) ≤ 2 * (2:ℝ)^j * V := by
  induction j with
  | zero =>
    simp only [pow_zero,lag,Finset.range_one,Finset.sum_singleton]
    linarith only [h.nn,h.start]
  | succ j ih =>
    rw [pow_succ'] at r
    have b := h.steps j (by omega)
    rw [pow_succ'] at b
    have a : 2^j ≤ N := by omega
    have k := ih (h.monotone (by omega)) a
    have z : ∑ i ∈ range (2^j), (d (2*2^j) - d (2^j+i)) ≤ (2:ℝ)^j * V := by
      calc
        _ ≤ ∑ _i ∈ range (2^j), V := by
          apply Finset.sum_le_sum
          intro i w
          have e := Finset.mem_range.mp w
          exact g.terminal (by omega : 2^j ≤ 2^j+i) (by omega) r h.nn b
        _ = _ := by simp
    rw [pow_succ',split_lag,Nat.cast_pow,Nat.cast_ofNat,pow_succ']
    linarith only [k,z,mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ (2:ℝ)^j)]

lemma Price.next (h : Price d j V) (g : Bends d N) (r : 2*2^j ≤ N)
    {i : ℕ} (l : i < 2^j) : d (i+2^j) - d (2^j) ≤ 2*V := by
  cases j with
  | zero =>
    simp [show i = 0 by simpa using l, h.nn]
  | succ j =>
    have a := h.steps j (by omega)
    have b : 2^j < (2:ℕ)^(j+1) := pow_lt_pow_right₀ (by decide) (by omega)
    apply g.adjacent b (by omega) (by omega) _ h.nn a
    rw [pow_succ'] at l ⊢
    omega

theorem Price.energy (h : Price d j V) (g : Bends d N) (r : 2*2^j ≤ N) :
    Band.energy (fun i => 1-d i) (2^j) ≤ 4 * (2:ℝ)^j * V := by
  rw [difference]
  calc
    _ ≤ ∑ i ∈ range (2^j), ((2*V)+(d (2^j)-d i)) := by
      refine Finset.sum_le_sum fun i a => ?_
      linarith only [h.next g r (Finset.mem_range.mp a)]
    _ = 2^j*(2*V) + lag d (2^j) := by
      rw [Finset.sum_add_distrib]
      simp [lag]
    _ ≤ _ := by linarith only [h.order g (by omega)]

end Band

end Step

#print axioms Step.Band.Price.monotone
#print axioms Step.Band.Price.order
#print axioms Step.Band.Price.next
#print axioms Step.Band.Price.energy

end YMCS.Torus.WilsonLoop.Time
