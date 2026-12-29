import CutLengthIterate
/-!
# Vanishing of every intensive energy cumulant of order at least two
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
open Mirror.Perturb
namespace Halving
variable {B t : ℝ} {z : ℂ} {d : ℕ}

def scaled (N : Shape) (k : ℤ) (β : ℝ) (d : ℕ) :=
  (β / BulkFree.volume N)^d * ‖iteratedDeriv d (Micro.jump N k β) 0‖

lemma scale_eq (N : Shape) (k : ℤ) (b : 0 < β) (c : ℝ) (d : ℕ) :
    ‖indexAt N k β c d‖ =
      scaled N k β d / ((96*exp c)^d * d.factorial) := by
  rw [indexAt,Micro.coef,norm_div,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (width_pos _ b _),Complex.norm_natCast,scaled,widthAt]
  ring_nf
  rw [one_div]

theorem intensive (a : 2 ≤ d) (l n m : ℕ) (u : 1 ≤ B) (e : 0 < δ) :
    ∀ᶠ j in atTop, ∀ x ∈ Set.Icc (1:ℝ) B, scaled (unitBox n m j 1) l (base j*x) d < δ := by
  obtain ⟨D,p⟩ := prices (by norm_num : (0:ℝ)<1)
  have r : 0 < (96*exp (Mirror.fee l D))^d * d.factorial := by positivity
  filter_upwards [single a l n m p u (div_pos e r)] with j w x h
  have g := w x h
  rw [scale_eq _ _ (mul_pos (base_pos j) (zero_lt_one.trans_le h.1)),
    div_lt_div_iff_of_pos_right r] at g
  exact g

theorem long (a : 2 ≤ d) (l n m : ℕ) (u : 1 ≤ B) (e : 0 < δ) :
    ∀ᶠ j in atTop, ∀ x ∈ Set.Icc (1:ℝ) B, scaled (unitBox n m j 2) l (base j*x) d < δ := by
  obtain ⟨D,p⟩ := prices (by norm_num : (0:ℝ)<1)
  have r : 0 < (96*exp (Mirror.fee l D))^d * d.factorial := by positivity
  have v := half_pos (div_pos e r)
  filter_upwards [single a l n m p u v, halves a u l n m p v] with j g w x h
  have f := w x h
  have q := g x h
  rw [← div_lt_div_iff_of_pos_right r,← scale_eq _ _
    (mul_pos (base_pos j) (zero_lt_one.trans_le h.1))]
  linarith only [f,q,v]

#print axioms scale_eq
#print axioms intensive
#print axioms long

end Halving

end YMCS.Marked.FiniteLevel.Flow
