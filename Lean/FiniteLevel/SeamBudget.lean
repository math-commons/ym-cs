import SeamIdentity
/-!
# Cost of an arbitrary list of plaquettes and of two such lists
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

def pack (f : Place N → Place N) : Test N := ∑ e, square (f e)

def rate (N : Shape) (β c : ℝ) := V N * (6 * exp c / β)

structure Budget (β : ℝ) (k : ℤ) (c : ℝ) (Y : Probe N) : Prop where
  unit : ‖probe β k Y 1‖ ≤ 1
  single : ∀ f : Place N → Place N, ‖probe β k Y (pack f)‖ ≤ rate N β c

variable {i : Axis}

def witness (L : List (Layer N i)) : Probe N := ⟨Layer.eval L,Layer.continuous L⟩

theorem prepared (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) (L : List (Layer N i)) :
    Budget β k c (witness L) := by
  refine ⟨?_,fun f => ?_⟩
  · rw [unit]
    exact Layer.expectation_bound d β k L
  rw [pack,map_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun e _ =>
    Mirror.mean_defect d p b w L (f e)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Near.places,rate,Physical.V]
  ring

theorem empty (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) : Budget β k c (1 : Probe N) := by
  exact prepared d p b w ([] : List (Layer N 2))

theorem two_lists (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) (f g : Place N → Place N) :
    ‖probe β k 1 (pack f * pack g)‖ ≤ 2*(rate N β c)^2 := by
  have q (e z : Place N) :
      ‖probe β k 1 (square e * square z)‖ ≤ 8 * exp c ^ 2 / β^2 := by
    rw [plain]
    simp only [ContinuousMap.mul_apply,Complex.ofReal_mul]
    exact pair_bound d p b w e z
  rw [pack,pack,sum_mul]
  simp only [mul_sum,map_sum]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun e _ => (norm_sum_le _ _).trans
    (sum_le_sum fun z _ => q (f e) (g z))).trans_eq ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,Near.places,rate,Physical.V]
  ring

#print axioms prepared
#print axioms empty
#print axioms two_lists

end Seam

end YMCS.Marked.FiniteLevel.Flow
