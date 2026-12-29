import PlateauDiscard
/-!
# Extending the trace comparison to twice the original width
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
lemma fifth_identity (x : ℝ) :
    x^5 = 5*x-4+(x^3+2*x^2+3*x+4)*(x-1)^2 := by ring

lemma fifth_span (p : 0 ≤ x) (z : x ≤ 2) :
    5*x-4 ≤ x^5 ∧ x^5 ≤ 5*x-4+26*(x-1)^2 := by
  have u : x^3 + 2*x^2 + 3*x + 4 ≤ 26 := by
    linarith only [z,pow_le_pow_left₀ p z 2,pow_le_pow_left₀ p z 3]
  rw [fifth_identity]
  exact ⟨le_add_of_nonneg_right (by positivity),
    add_le_add le_rfl (mul_le_mul_of_nonneg_right u (sq_nonneg _))⟩

lemma fifth_point (p : 0 ≤ x) (a : 0 < h) (e : spread h x ≤ 4*δ) (q : δ ≤ 1/128) :
    5*x^(1+h)-4*x ≤ x^(1+5*h) ∧
    x^(1+5*h) ≤ 5*x^(1+h)-4*x+26*spread h x := by
  have y : x^h ≤ 2 := by
    rcases le_total x 1 with v|v
    · exact (Real.rpow_le_one p v a.le).trans (by norm_num)
    rw [spread] at e
    have c := le_mul_of_one_le_left (sq_nonneg (x^h-1)) v
    nlinarith
  obtain ⟨l,u⟩ := fifth_span (Real.rpow_nonneg p _) y
  have r : x^(5*h) = (x^h)^5 := by
    rw [mul_comm,Real.rpow_mul p]
    norm_cast
  rw [Real.rpow_add_of_nonneg p one_pos.le a.le,
    Real.rpow_add_of_nonneg p one_pos.le (by positivity : 0 ≤ 5*h),r,rpow_one,spread]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left l p]
  linarith only [mul_le_mul_of_nonneg_left u p]

lemma Flat.fifth (a : Flat f d B δ) (w : HeatList f X)
    (hp : 0 < h) (l : 1+2*h ≤ B) (q : δ ≤ 1/128) :
    |exp (f (1+5*h))-d| ≤ 128*δ := by
  have y := w.2.2 1 one_pos
  simp only [rpow_one] at y
  have z := ((w.2.2 _ (by positivity : 0 < 1+h)).mul_left 5).sub (y.mul_left 4)
  have t := w.2.2 _ (by positivity : 0 < 1+5*h)
  have b := hasSum_le (fun j => (fifth_point (w.1 j) hp (a.point w hp l j) q).1) z t
  have c := hasSum_le (fun j => (fifth_point (w.1 j) hp (a.point w hp l j) q).2)
    t (z.add ((spread_sum w hp).mul_left 26))
  have m := abs_le.mp (a 1 ⟨le_rfl,by linarith⟩)
  have n := abs_le.mp (a (1+h) ⟨by linarith,by linarith⟩)
  rw [abs_le]
  constructor <;> linarith only [b,c,m.1,m.2,n.1,n.2,a.spread_total hp l]

theorem Flat.twice (a : Flat f d B δ) (w : HeatList f X)
    (p : 3 ≤ B) (q : δ ≤ 1/128) : Flat f d (2*B) (128*δ) := by
  rintro t ⟨j,k⟩
  rcases le_or_gt t B with v|v
  · have g := a _ ⟨j,v⟩
    linarith only [g,abs_nonneg (exp (f t)-d)]
  have u := a.fifth w (by linarith : 0 < (t-1)/5) (by linarith) q
  rwa [show 1+5*((t-1)/5) = t by ring] at u

#print axioms fifth_identity
#print axioms fifth_span
#print axioms fifth_point
#print axioms Flat.fifth
#print axioms Flat.twice
end YMCS.Marked.FiniteLevel.Plateau
