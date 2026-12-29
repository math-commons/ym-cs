import SeamCircle
/-!
# Exponential growth with spatial spectators on every fixed complex disk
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
variable {t : Date cut}
variable {I : Type} {lmt : Filter I} {W : I → Shape} {b g : I → ℝ} {L : Period}
variable {i : Axis} {z : ℂ} {d : ℕ}
open Torus.WilsonLoop.Time Torus.WilsonLoop.Time.Ribbon Mirror.Perturb
variable {u : C(ℝ,ℂ)} {S : Finset (Place N)}

theorem portion_cost (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Mirror.Funded N β k D c) (hr : 0 < r) (a : r ≤ 1) (h : ‖z‖ ≤ r * (β/2))
    (S : Finset (Place N)) (A : List (Layer N i)) :
    ‖functional β k A (∏ e ∈ S, osc (diffExp z) e)‖ ≤ (r*(exp c * 4))^S.card := by
  rw [recover β hr,map_smul,smul_eq_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,mul_pow]
  exact mul_le_mul_of_nonneg_left
    (circle d b p w (portion_le hr (fun _ t => difference_le h hr.le a t)) S A)
    (pow_nonneg hr.le _)

theorem all_cost (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Mirror.Funded N β k D c) (hr : 0 < r) (a : r ≤ 1) (h : ‖z‖ ≤ r * (β/2))
    (S : Finset (Place N)) (A : List (Layer N i)) :
    ‖functional β k A (Mirror.Perturb.total S z)‖ ≤ (1+r*(exp c * 4))^S.card := by
  rw [Mirror.Perturb.total,prod_one_add,map_sum]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun T _ => portion_cost d b p w hr a h T A).trans_eq ?_
  simpa only [prod_const] using (prod_one_add (f:=fun _ : Place N => r*(exp c * 4)) S).symm

theorem volume_cost (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Mirror.Funded N β k D c) (hr : 0 < r) (a : 2*r ≤ V N) (h : ‖z‖ ≤ r)
    (A : List (Layer N i)) :
    ‖functional β k A (Mirror.Perturb.total univ (z * ↑(β / V N)))‖ ≤
      exp (24*r*exp c) := by
  have n := Vpos N
  have s : 0 < β := by linarith
  have e : ‖z * ↑(β / V N)‖ ≤ (2*r / V N) * (β/2) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos s n)]
    exact (mul_le_mul_of_nonneg_right h (div_pos s n).le).trans_eq (by ring)
  refine (all_cost d b p w (by positivity) ((div_le_one n).mpr a) e univ A).trans ?_
  let y := 2*r / V N * (exp c * 4)
  have t : 0 < y := by unfold y; positivity
  have v : ((univ : Finset (Place N)).card:ℝ)*y = 24*r*exp c := by
    rw [card_univ,Near.places]
    change 3*V N*y = _
    unfold y
    field_simp
    ring
  rw [← v,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact add_one_le_exp _) _

#print axioms portion_cost
#print axioms all_cost
#print axioms volume_cost

end Seam

end YMCS.Marked.FiniteLevel.Flow
