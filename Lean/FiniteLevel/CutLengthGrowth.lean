import CutLengthMean
/-!
# Local boundedness of the full rescaled partition ratio on the complex plane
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

def responseAt (N : Shape) (k : ℤ) (β c : ℝ) (z : ℂ) :=
  Mirror.Perturb.ratio β k (univ : Finset (Place N)) ((widthAt N β c:ℂ)*z)

def discrepancy (N : Shape) (k : ℤ) (β c : ℝ) (z : ℂ) :=
  responseAt N k β c z * Complex.exp (-(indexAt N k β c 1 * z)) - 1

lemma smooth (N : Shape) (k : ℤ) (β c : ℝ) :
    Differentiable ℂ (discrepancy N k β c) := by
  have a : Differentiable ℂ (responseAt N k β c) :=
    (entire β k [] _).comp (differentiable_id.const_mul _)
  unfold discrepancy
  fun_prop

lemma growth {q : ℕ} (v : 0 < t) (c : ℝ) :
    (1 + (t * Mirror.Perturb.relative c q) * (exp c * 4))^q ≤ exp (t/4) := by
  set y := t * Mirror.Perturb.relative c q * (exp c * 4)
  have a : 0 ≤ y := mul_nonneg (mul_nonneg v.le (relative_pos _ _).le) (by positivity)
  have u : (q:ℝ)*y ≤ t/4 := by
    have e : 0 < max 1 (q:ℝ) := by positivity
    unfold y Mirror.Perturb.relative
    field_simp
    linarith [le_max_right (1:ℝ) (q:ℝ)]
  refine le_trans ?_ (Real.exp_le_exp.mpr u)
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact add_one_le_exp _) _

theorem response_bound (u : ready N β) (p : Prices 1 D) (k : ℤ) (v : 0 < t)
    (q : t ≤ BulkFree.volume N) (a : ‖z‖ ≤ t) :
    ‖responseAt N k β (Mirror.fee k D) z‖ ≤ exp (t/4) := by
  let c := Mirror.fee k D
  let S : Finset (Place N) := univ
  have b : 0 < β := by linarith only [u.2.1]
  have j : 1 ≤ 16 * exp c := one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_exp_iff.mpr (Mirror.fee_nn p k))
  have g : (S.card:ℝ) = 3 * BulkFree.volume N := by
    simp only [S,card_univ,Near.places]
  have y := relative_pos c S.card
  have e : t * Mirror.Perturb.relative c S.card ≤ 1 := by
    rw [Mirror.Perturb.relative,← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact (show t ≤ S.card by linarith only [q,g,v]).trans ((le_max_right 1 _).trans
      (le_mul_of_one_le_left (by positivity) j))
  have f : ‖(widthAt N β c:ℂ)*z‖ ≤ t * Mirror.Perturb.relative c S.card * (β/2) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (width_pos _ b _),
      widthAt,← Micro.price_id,Mirror.Perturb.radius]
    exact (mul_le_mul_of_nonneg_left a (mul_pos y (half_pos b)).le).trans_eq (by ring)
  have w := change_bound u.1 u.2.1 p (Mirror.fund p k u.2.2) (mul_pos v y) e f S []
  rw [mul_sub,map_sub,mul_one] at w
  have o : Torus.WilsonLoop.Time.Ribbon.mean β k (Torus.WilsonLoop.Time.Ribbon.data
      ([] : List (Layer N 2))) = 1 := by
    change expectation β k (Layer.eval ([] : List (Layer N 2))) = _
    rw [← Mirror.Perturb.origin β k _ S]
    exact start k b.le S
  rw [o] at w
  change ‖responseAt N k β c z - 1‖ ≤ _ at w
  have w' := (norm_sub_norm_le _ _).trans w
  rw [norm_one] at w'
  exact (sub_le_sub_iff_right _).mp w' |>.trans (growth v c)

#print axioms smooth
#print axioms growth
#print axioms response_bound

end Halving

end YMCS.Marked.FiniteLevel.Flow
