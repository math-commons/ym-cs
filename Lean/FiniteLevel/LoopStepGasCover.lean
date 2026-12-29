import LoopStepGasActivate
/-!
# Charging deletions and preoccupations by per-slot incidence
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

def hit (d : ι → ℝ) (J : ι → Finset E) (s : List ι) (x : E) :=
  (s.map fun i => if x ∈ J i then d i else 0).sum

omit [Fintype κ] in
theorem union_bound (d : ι → ℝ) (J : ι → Finset E) (s : List ι) (I : Finset E)
    (h : ∀ i, 0 ≤ d i) :
    (s.map fun i => if Disjoint (J i) I then (0:ℝ) else d i).sum ≤
       ∑ x ∈ I, hit d J s x := by
  induction s with
  | nil => simp [hit]
  | cons i s ih =>
    simp only [hit,List.map_cons,List.sum_cons,sum_add_distrib] at *
    apply add_le_add _ ih
    split
    · exact sum_nonneg (fun x _ => by split; exact h _; exact le_rfl)
    rename_i q
    obtain ⟨x,y,z⟩ := not_disjoint_iff.mp q
    have k := single_le_sum (f:=fun x => if x ∈ J i then d i else 0)
      (fun x _ => by split; exact h _; exact le_rfl) z
    rwa [if_pos y] at k

omit [Fintype κ] in
theorem union_price (d : ι → ℝ) (J : ι → Finset E) (s : List ι) (I : Finset E)
    {D : ℝ} (h : ∀ i, 0 ≤ d i) (p : ∀ x, hit d J s x ≤ D) :
    (s.map fun i => if Disjoint (J i) I then (0:ℝ) else d i).sum ≤ I.card * D := by
  apply (union_bound d J s I h).trans
  simpa using (sum_le_sum (s:=I) (fun x _ => p x))

theorem toll_card (P : ι → Piece E V κ) (z : ι → ℂ) (s : List ι) (I : Finset E)
    {D : ℝ}
    (p : ∀ x, hit (fun i => (P i).drop (z i)) (fun i => (P i).slots) s x ≤ D) :
    toll P z I s ≤ I.card * D := by
  apply le_trans _ (union_price (fun i => (P i).drop (z i)) _ _ _
    (fun i => (P i).drop_nn _) p)
  clear p
  induction s with
  | nil => exact le_rfl
  | cons i s ih =>
    rw [toll,List.map_cons,List.sum_cons]
    split <;> simp_all

def due (P : ι → Piece E V κ) (w : ι → ℂ) (i : ι) := ‖w i‖ * (P i).cost

theorem due_nn (P : ι → Piece E V κ) (w : ι → ℂ) (i : ι) : 0 ≤ due P w i :=
  mul_nonneg (norm_nonneg _) (P i).cost_nn

end Gas

end Step

#print axioms Step.Gas.union_bound
#print axioms Step.Gas.union_price
#print axioms Step.Gas.toll_card
#print axioms Step.Gas.due_nn

end YMCS.Torus.WilsonLoop.Time
