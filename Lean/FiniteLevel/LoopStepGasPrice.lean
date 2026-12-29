import LoopStepGasCover
/-!
# Activation from the interval incidence and slot estimates alone
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Gas
variable {E V κ : Type} [Fintype κ]

variable {ι : Type} {s : List ι} {P : ι → Piece E V κ}
  {w z : ι → ℂ} {a L b d D : ℝ} {J : ι → Finset E}

theorem bill_estimate
    (p : ∀ x, hit (fun i => (P i).drop (z i)) (fun i => (P i).slots) s x ≤ D)
    (r : ∀ x, hit (due P w) J s x ≤ b)
    (c : (s.map fun i => due P w i * ((J i).card * D)).sum ≤ d) (B : Finset E) :
    (s.map (bill P w z J s B)).sum ≤ d + b*B.card := by
  have y := union_price _ J s B (due_nn P w) r
  rw [mul_comm _ b] at y
  have h := add_le_add c y
  refine le_trans ?_ h
  rw [← List.sum_map_add]
  apply List.sum_le_sum
  intro i _
  rw [bill,← due]
  by_cases f : Disjoint B (J i)
  · rw [if_pos f,if_pos f.symm,add_zero]
    exact mul_le_mul_of_nonneg_left (toll_card P z s _ p) (due_nn ..)
  have n : ¬Disjoint (J i) B := fun e => f e.symm
  rw [if_neg f,if_neg n,mul_one]
  exact le_add_of_nonneg_left (mul_nonneg (due_nn ..)
    ((toll_nn P z (J i) s).trans (toll_card P z s (J i) p)))

theorem close_level [Finite E] [Finite V]
    {g : ℝ → ι → ℂ} {f : Reading E V}
    (u : ∀ t i, HasDerivAt (fun r => g r i) (w i) t)
    (init : Strict a L P (g 0) s f)
    (l : 0 < L) (m : 0 < d) (n : 0 ≤ b) (p : a + 2*b ≤ 1)
    (clean : ∀ i ∈ s, w i ≠ 0 → Clear (P i) (J i) f)
    (x : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ y,
      hit (fun i => (P i).drop (g t i)) (fun i => (P i).slots) s y ≤ D)
    (r : ∀ y, hit (due P w) J s y ≤ b)
    (c : (s.map fun i => due P w i * ((J i).card * D)).sum ≤ d) :
    Strict (a+2*b) (L*Real.exp (2*d)) P (g 1) s f := by
  simpa [envelope] using activated u init l m n p clean
    (fun t h => bill_estimate (x t h) r c) 1 (Set.right_mem_Icc.mpr zero_le_one)

end Gas

end Step

#print axioms Step.Gas.bill_estimate
#print axioms Step.Gas.close_level

end YMCS.Torus.WilsonLoop.Time
