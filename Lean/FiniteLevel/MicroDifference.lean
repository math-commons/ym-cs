import MicroGeometry
/-!
# The signed complex change in the log thermal ratio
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
namespace Micro
variable {z : ℂ} {f : ℂ → ℂ} {R t : ℝ}

def jump (N : Shape) (k : ℤ) (β : ℝ) := Mirror.Perturb.free β k (univ : Finset (Place N))

def change (k : ℤ) (n m j : ℕ) (x : ℝ) (z : ℂ) :=
  2 * jump (unitBox n m j 1) k (base j*x) z - jump (unitBox n m j 2) k (base j*x) z

lemma jump_estimate (u : suitable N j) (p : Prices 1 D) (h : PeriodBand j β) (k : ℤ)
    (e : ‖z‖ ≤ Mirror.Perturb.radius β (Mirror.fee k D) (univ : Finset (Place N)).card) :
    DifferentiableAt ℂ (jump N k β) z ∧ ‖jump N k β z‖ ≤ 1/2 := by
  have b := u.2.1.trans h.1
  have w := Mirror.fund p k ((Real.log_le_log h.pos h.2).trans u.2.2)
  exact ⟨free_at u.1 b p w e, free_bound u.1 b p w e⟩

theorem controlled (u : suitable (unitBox n m j 1) j) (v : suitable (unitBox n m j 2) j)
    (p : Prices 1 D) (h : x ∈ Set.Icc (1:ℝ) 2) (k : ℤ) :
    Disk (change k n m j x) (reach (Mirror.fee k D) n m j) := by
  have q := rel j h
  have a (z : ℂ) (e : ‖z‖ ≤ reach (Mirror.fee k D) n m j) :=
    jump_estimate u p q k (e.trans (fits_one q _ n m))
  have b (z : ℂ) (e : ‖z‖ ≤ reach (Mirror.fee k D) n m j) :=
    jump_estimate v p q k (e.trans (fits_two q _ n m))
  refine ⟨reach_pos _ _ _ _,fun z e => ((a z e).1.const_mul 2).sub (b z e).1,fun z e => ?_⟩
  rw [change]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith only [(a z e).2,(b z e).2]

theorem change_eq (k : ℤ) (n m j : ℕ) (h : x ∈ Set.Icc (1:ℝ) 2)
    (q : y ∈ Set.Icc (1:ℝ) 2) :
    change k n m j x (↑(base j * (x-y))) =
      ↑(logRatio k n m j y - logRatio k n m j x) := by
  have a := (rel j h).pos.le
  have b : 0 ≤ base j * x - base j * (x-y) := by
    linarith only [(rel j q).pos]
  rw [change,jump,jump,real_change _ k a b,real_change _ k a b,
    show base j * x - base j * (x-y) = base j * y by ring]
  unfold logRatio board ratioLog unitBox
  push_cast
  ring

#print axioms jump_estimate
#print axioms controlled
#print axioms change_eq

end Micro

end YMCS.Marked.FiniteLevel.Flow
