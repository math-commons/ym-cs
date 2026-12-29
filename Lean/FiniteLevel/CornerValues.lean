import CornerHeight
/-!
# Eliminating the volume term and all logarithms from the test
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Corner
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox FiveBox.CapSignal
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
open Torus.ShortTrace (Padded)
open Ladder
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

def Compare (D : Logs) (L : ℕ) (C : ℝ) :=
  D (1,1,1)^(L^3) ≤ C^(L^3) * D (L,L,L) ∧
  D (1,1,L)^(L^2) ≤ C^(L^2) * D (L,L,L) ∧
  D (1,L,L)^L ≤ C^L * D (L,L,L)

variable {D : Logs} {s₁ : Shape3}

lemma root (h : 0 < L) (u : 0 < m) (v : vol s₁ * (m:ℝ) = (L:ℝ)^3)
    (p : 0 < D s₁) (q : 0 < D (L,L,L)) (c : 0 < C) :
    D s₁ ^ m ≤ C^m * D (L,L,L) ↔ value (log ∘ D) L s₁ ≤ C := by
  have a : value (log ∘ D) L s₁ ^ m = D s₁ ^ m / D (L,L,L) := by
    simp only [value,Function.comp_apply,slope,← exp_nat_mul]
    rw [mul_sub,show (m:ℝ)*(log (D (L,L,L))/(L:ℝ)^3 * vol s₁) = log (D (L,L,L)) by
      rw [mul_left_comm, mul_comm (m:ℝ), v,div_mul_cancel₀ _ (by positivity)],
      exp_sub,exp_nat_mul,exp_log p,exp_log q]
  rw [← div_le_iff₀ q,← a]
  exact pow_le_pow_iff_left₀ (exp_pos _).le c.le u.ne'

theorem compare_iff (h : 0 < L) (c : 0 < C)
    (u : 0 < D (1,1,1)) (v : 0 < D (1,1,L)) (w : 0 < D (1,L,L)) (p : 0 < D (L,L,L)) :
    Compare D L C ↔ Three (log ∘ D) L C := by
  rw [Compare,Three,
    root h (pow_pos h 3) (by simp [vol]) u p c,
    root h (pow_pos h 2) (by simp [vol]; ring) v p c,
    root h h (by simp [vol]; ring) w p c]

theorem finite_iff {D : ℕ → Logs} (p : ∀ s, ∀ᶠ j in atTop, 0 < D j s)
    (h : 0 < L) (c : 0 < C) :
    ∀ᶠ j in atTop, Compare (D j) L C ↔ Three (log ∘ D j) L C := by
  filter_upwards [p (1,1,1),p (1,1,L),p (1,L,L),p (L,L,L)] with _ i j k q
  exact compare_iff h c i j k q

#print axioms root
#print axioms compare_iff
#print axioms finite_iff
end YMCS.Marked.FiniteLevel.Corner
