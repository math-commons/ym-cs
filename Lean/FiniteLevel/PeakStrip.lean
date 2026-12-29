import PeakFrames
/-!
# Parallel transport across a translated path and a gauge with controlled oscillation
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Peak

variable {ι R : Type} [Fintype ι] [NormedDivisionRing R] [NormedAlgebra ℝ R]
  {h s d : ℝ} {U A B V : R}


inductive Strip (h : ℝ) : ℕ → R → R → R → R → Prop
  | empty {z : R} (uz : ‖z‖ = 1) (vz : ‖z-1‖ ≤ h) : Strip h 0 z 1 1 z
  | cons {n : ℕ} {u v x y a b z : R}
      (vx : ‖x‖ = 1) (vy : ‖y‖ = 1) (sx : ‖x-1‖ ≤ h) (sy : ‖y-1‖ ≤ h)
      (step : ‖u*y - x*v‖ ≤ h^2)
      (rest : Strip h n v a b z) :
      Strip h (n+1) u (x*a) (y*b) z

variable {n : ℕ}

omit [NormedAlgebra ℝ R] in
lemma append {x a : R} (g : ‖x‖ = 1) (v : ‖x-1‖ ≤ h) (s : ‖a-1‖ ≤ n*h) :
    ‖x*a-1‖ ≤ (↑(n+1:ℕ):ℝ)*h := by
  rw [show x*a-1=x*(a-1)+(x-1) by rw [mul_sub,mul_one]; abel]
  apply (norm_add_le _ _).trans
  rw [norm_mul,g,one_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact add_le_add s v

omit [NormedAlgebra ℝ R] in
theorem Strip.prices (t : Strip h n U A B V) :
    ‖V‖ = 1 ∧ ‖V-1‖ ≤ h ∧ ‖A‖ = 1 ∧ ‖B‖ = 1 ∧
      ‖A-1‖ ≤ n*h ∧ ‖B-1‖ ≤ n*h ∧ ‖U*B - A*V‖ ≤ n*h^2 := by
  induction t with
  | empty x y => simp [x,y]
  | @cons n u v x y a b z vx vy sx sy step _ ih =>
    obtain ⟨f,g,i,j,p,q,r⟩ := ih
    refine ⟨f,g,by rw [norm_mul,vx,i,one_mul],by rw [norm_mul,vy,j,one_mul],
      append vx sx p,append vy sy q,?_⟩
    rw [show u*(y*b) - (x*a)*z = (u*y-x*v)*b + x*(v*b-a*z) by
      simp only [mul_sub,sub_mul,mul_assoc]
      abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,vx,j,mul_one,one_mul,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm]
    exact add_le_add r step

theorem smooth (p : Law ι) {X Y Z : ι → R} {length : ι → ℕ}
    (u : ‖U‖ = 1) (a : 0 ≤ h) (b : (n:ℝ)*h ≤ 1/2)
    (v : ∀ i, length i ≤ n)
    (t : ∀ i, Strip h (length i) U (X i) (Y i) (Z i)) :
    ‖unit (p.avg X) - 1‖ ≤ 2*(n*h) ∧
    ‖(unit (p.avg X))⁻¹ * (U * unit (p.avg Y)) - p.avg Z‖ ≤
        (12*n+2)*h^2 := by
  have w (i) := (t i).prices
  have l (i) : (length i:ℝ) ≤ n := by exact_mod_cast v i
  have x (i) := (w i).2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (l i) a)
  have y (i) := (w i).2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (l i) a)
  have z (i) := (w i).2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right (l i) (sq_nonneg h))
  refine ⟨(near_unit (p.near x) b).2,?_⟩
  exact (frames p u (fun i => (w i).2.2.1) (fun i => (w i).1)
    x y (fun i => (w i).2.1) b z).trans_eq (by ring)

#print axioms append
#print axioms Strip.prices
#print axioms smooth

end YMCS.Peak
