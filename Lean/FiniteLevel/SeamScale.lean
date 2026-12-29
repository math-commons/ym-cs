import SeamNorm
/-!
# Adjustable reflection estimates with a finite set of exceptional layers
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Physical
namespace Seam
variable {Y : Probe N} {F G : Test N} {a r : ℝ}
variable {cut : SiteCut.Cut N}

lemma Left.smul (a : Left cut F) (r : ℝ) : Left cut (r • F) := by
  intro B U V
  simp only [ContinuousMap.smul_apply,a B U V]

lemma form_smul (cut : SiteCut.Cut N) (β : ℝ) (k : ℤ) (F : Test N) (r : ℝ) :
    form cut β k (r • F) = r^2 * form cut β k F := by
  rw [form,map_smul,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,Complex.real_smul,
    Complex.real_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul,form,sq,mul_assoc]

lemma weighted (a : Left cut F ∨ Left cut (mirror cut F)) (y : OnWall cut Y)
    (k : ℤ) (p : 0 ≤ β) (b : 0 ≤ r) :
    2*r*‖probe β k Y F‖ ≤ r^2 * form cut β k F + 1 := by
  have t : Left cut (r • F) ∨ Left cut (mirror cut (r • F)) := by
    rw [map_smul]
    exact a.imp (fun v => v.smul _) (fun v => v.smul _)
  have h := either t y k p
  rwa [form_smul,norm_smul,abs_of_nonneg b,← mul_assoc] at h

variable {J : Type} [Fintype J] {S : Finset J} {P : J → Test N}

def price (r C : ℝ) := (2*r+r^2)*C

theorem allowance (k : ℤ) (u : 0 ≤ β) (y : OnWall cut Y) (b : 0 ≤ r)
    (a : ∀ i ∉ S, Left cut (P i) ∨ Left cut (mirror cut (P i)))
    (v : ∀ i ∈ S, ‖probe β k Y (P i)‖ ≤ C ∧ -C ≤ form cut β k (P i)) :
    2*r*‖probe β k Y (∑ i, P i)‖ ≤
      r^2 * (∑ i, form cut β k (P i)) + Fintype.card J + S.card * price r C := by
  have z (i : J) :
      2*r*‖probe β k Y (P i)‖ ≤ r^2 * form cut β k (P i) + 1 +
        (if i ∈ S then price r C else 0) := by
    by_cases h : i ∈ S
    · rw [if_pos h,price]
      linarith only [mul_le_mul_of_nonneg_left (v i h).1 (mul_nonneg two_pos.le b),
        mul_le_mul_of_nonneg_left (v i h).2 (sq_nonneg r)]
    rw [if_neg h,add_zero]
    exact weighted (a i h) y k u b
  rw [map_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg two_pos.le b)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (s:=univ) fun i _ => z i).trans_eq ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter]
  simp

#print axioms form_smul
#print axioms weighted
#print axioms allowance

end Seam

end YMCS.Marked.FiniteLevel.Flow
