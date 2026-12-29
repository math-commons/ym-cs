import OddSector
/-!
# Excluding a heavy odd mode by a rational change of cut
Only one denominator Q is needed for each rank. The compatible spectra,
identity for each shift and parity of each mode are still Wilson hypotheses.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Projection
lemma find_width (r : ℕ) : ∃ n : ℕ, 0 < n ∧ 64*(r+1) ≤ 2^n ∧
    2^n*2^n ≤ spanAt r := by
  have p : ∃ n : ℕ, 64*(r+1) ≤ 2^n := ⟨64*(r+1),Nat.lt_two_pow_self.le⟩
  let n := Nat.find p
  have l : 64*(r+1) ≤ 2^n := Nat.find_spec p
  have v : 0 < n := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,pow_zero] at l
    omega
  have q : 2^n ≤ 128*(r+1) := by
    have a : 2^(n-1) < 64*(r+1) :=
      Nat.lt_of_not_ge (Nat.find_min p (show n-1 < n by omega))
    rw [show n = n-1+1 by omega,pow_succ]
    omega
  exact ⟨n,v,l,(Nat.mul_le_mul q q).trans_eq (by unfold spanAt; ring)⟩

namespace Schedule
variable {B : Schedule} {l j r t m x y : ℕ} {U : Modes}

variable {Q : ℕ}

structure Spectrum (B : Schedule) (l j : ℕ) (U : Modes) (Q y : ℕ) where
  f : Phase Q 1
  A : ℕ → ℝ
  nn : ∀ j, 0 ≤ A j
  sum : ∑ i ∈ range Q, A i = primed (B.logs l j) (1,Q,y)
  odd : ∀ i ∈ U Q y, ∃ s, s < Q ∧ Odd s ∧ B.scaledWeights l j Q y i ≤ A s
  recut : ∀ c M k : ℕ, 0 < c → 0 < M → Even M → 2^k ∣ M → c*(M*2^k) = Q →
    ∃ D : Recut f A c M (2^k),
      ∑ i ∈ range (M*2^k), D.weights i = primed (B.logs l j) (c,M*2^k,y)

def RationalCuts (B : Schedule) (l j r : ℕ) (U : Modes) :=
  ∃ n : ℕ, 0 < n ∧ 64*(r+1) ≤ 2^n ∧ 2^n*2^n ≤ spanAt r ∧
    ∀ y : ℕ, 2 ≤ y → y ≤ spanAt r → Nonempty (B.Spectrum l j U (2^n*2^n) y)

lemma traces_le (a : Fit (B.logs l j) r) (p : 0 < t) (q : 0 < x)
    (v : t*x ≤ spanAt r) (h : 0 < y) (z : y ≤ spanAt r) :
    primed (B.logs l j) (t,x,y) ≤ (r:ℝ)+1 := by
  have c : t*x*y ≤ spanAt r^2 := by rw [sq]; exact Nat.mul_le_mul v z
  have g := (abs_le.mp ((fit_grid a).2 t x y ⟨p,q,h,by omega⟩)).2
  unfold tiny at g
  linarith only [a.count,g]

theorem RationalCuts.long (u : B.RationalCuts l j r U)
    (a : Fit (B.logs l j) r) : B.LongSide l j r U := by
  obtain ⟨n,h,v,w,data⟩ := u
  have ell : 64*((r:ℝ)+1) ≤ 2^n := by exact_mod_cast v
  have even : Even (2^n*2^n) := by
    obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [e,pow_succ']
    exact (even_two_mul _).mul_right _
  obtain ⟨q,e⟩ := even
  rw [← two_mul] at e
  have pos : 0 < 2^n*2^n := by positivity
  intro y p z
  refine ⟨q,by omega,by omega,?_⟩
  rw [← e]
  obtain ⟨D⟩ := data y p z
  intro i b
  obtain ⟨s,d,o,g⟩ := D.odd i b
  have y0 : 0 < y := by omega
  have l := traces_le a one_pos pos (by rwa [one_mul]) y0 z
  rw [← D.sum] at l
  refine g.trans ((exclusion (f:=D.f) rfl d o l (by positivity) ell ?_).trans (by norm_num))
  intro c M k ip jp ev dv prod
  obtain ⟨R,t⟩ := D.recut c M k ip jp ev dv prod
  exact ⟨R,t.trans_le (traces_le a ip (by positivity) (prod.trans_le w) y0 z)⟩

theorem from_cuts (u : B.Cuts l j U) (d : B.RationalCuts l j r U)
    (a : Fit (B.logs l j) r) : B.Propagates l j r :=
  u.propagate a (d.long a)

end Schedule

#print axioms find_width
#print axioms Schedule.traces_le
#print axioms Schedule.RationalCuts.long
#print axioms Schedule.from_cuts

end FiveBox
end YMCS.Marked.FiniteLevel
