import PackLogGate
/-!
# A second trace difference controls every weight near a constant heat value
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
def Flat (f : ℝ → ℝ) (d B δ : ℝ) :=
  ∀ t ∈ Set.Icc (1:ℝ) B, |exp (f t) - d| ≤ δ

def spread (h x : ℝ) := x * (x ^ h - 1)^2

lemma spread_nn (h : ℝ) (q : 0 ≤ x) : 0 ≤ spread h x := mul_nonneg q (sq_nonneg _)

lemma spread_eq (q : 0 ≤ x) (p : 0 < h) :
    spread h x = x^(1+2*h) - 2*x^(1+h) + x := by
  rw [spread,Real.rpow_add_of_nonneg q one_pos.le (mul_pos two_pos p).le,
    Real.rpow_add_of_nonneg q one_pos.le p.le,Real.rpow_one,mul_comm (2:ℝ) h,
    Real.rpow_mul q,Real.rpow_two]
  ring

theorem spread_sum (w : HeatList f X) (p : 0 < h) :
    HasSum (fun j => spread h (X j))
      (exp (f (1+2*h)) - 2*exp (f (1+h)) + exp (f 1)) := by
  have y := w.2.2 1 one_pos
  simp only [rpow_one] at y
  simp_rw [fun j => spread_eq (w.1 j) p]
  exact ((w.2.2 _ (by positivity)).sub ((w.2.2 _ (by positivity)).mul_left 2)).add y

lemma Flat.spread_total (a : Flat f d B δ) (p : 0 < h) (y : 1+2*h ≤ B) :
    exp (f (1+2*h)) - 2*exp (f (1+h)) + exp (f 1) ≤ 4*δ := by
  linarith only [(abs_le.mp (a _ ⟨by linarith,y⟩)).2,
    (abs_le.mp (a (1+h) ⟨by linarith,by linarith⟩)).1,
    (abs_le.mp (a 1 ⟨le_rfl,by linarith⟩)).2]

lemma Flat.point (a : Flat f d B δ) (w : HeatList f X) (p : 0 < h)
    (y : 1+2*h ≤ B) (i : ℕ) : spread h (X i) ≤ 4*δ :=
  (le_hasSum (spread_sum w p) i (fun j _ => spread_nn _ (w.1 j))).trans (a.spread_total p y)

theorem Flat.cluster (a : Flat f d B δ) (w : HeatList f X) (p : 0 < h)
    (y : 1+2*h ≤ B) (v : 1/2 ≤ X i) : (X i ^ h - 1)^2 ≤ 8*δ := by
  have e := a.point w p y i
  rw [spread] at e
  linarith only [e,mul_le_mul_of_nonneg_right v (sq_nonneg (X i ^ h-1))]

#print axioms spread_eq
#print axioms spread_sum
#print axioms Flat.spread_total
#print axioms Flat.point
#print axioms Flat.cluster
end YMCS.Marked.FiniteLevel.Plateau
