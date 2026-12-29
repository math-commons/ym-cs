import SchurLowLift
/-!
# The true high displacement at the inverse square root of the output coupling
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Prediction
open YMCS.Ward.Path YMCS.HighForm.Series
open Filter
open scoped Topology
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {C : Schur.Cov (fine l M)} {A : YMCS.Torus.Field (fine l M) → ℝ}
variable (B : Branch l M β τ A)
variable (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
variable (W : Form (Slice.bare l M τ (normalizedAction β A) 1 1))

def highLift : Space2 l M →+ Fields (fine l M) :=
  AddMonoidHom.mk' (fun z => filled (Real.sqrt (l.val/β) • YMCS.HighForm.root W.symm z)) (by
    intro x y
    rw [map_add,smul_add,filled_add])

lemma high_scale (l : ℕ+) (β : ℝ) :
    Real.sqrt (l.val/β) = (Real.sqrt (β/l.val))⁻¹ := by
  rw [← Real.sqrt_inv,inv_div]

theorem high_offset (z : Space2 l M) :
    highLift W z = filled (offset W (Real.sqrt (l.val/β)) z.ofLp) := by
  rw [Slice.offset, WithLp.toLp_ofLp]
  rfl

include old in
theorem high_onto (x : Fields (fine l M)) (q : x ∈ tree l M) :
    ∃ h, highLift W h = x := by
  have r := (Schur.history (solved_history old)).1
  obtain ⟨v,e⟩ := form_offset_onto W
    (show Real.sqrt (l.val/β) ≠ 0 by positivity) (restrictFree l M (asSpace x))
  exact ⟨WithLp.toLp 2 v, by rw [high_offset,WithLp.ofLp_toLp,e,filled_onto q]⟩

include old in
theorem high_cost (z : Space2 l M) :
    joined l M β τ C 0 (highLift W z) = ‖z‖^2 := by
  have r := (Schur.history (solved_history old)).1
  have p : 0 < (l.val:ℝ)/β := by positivity
  rw [high_offset,join_null]
  apply mul_left_cancel₀ p.ne'
  rw [← normalized_vacuum old W,form_square,Real.sq_sqrt p.le,WithLp.toLp_ofLp]

include old ht in
theorem compact_match :
    Matched (metric β C) (metric (β/l.val) (Schur.step l M τ C))
      (fun y h => lowLift B y + highLift W h) :=
  joined_matched (solved_history old) ht (low_tree B) (low_cost B old ht)
    (high_onto old W) (high_cost old W)

#print axioms high_scale
#print axioms high_offset
#print axioms high_onto
#print axioms high_cost
#print axioms compact_match

end YMCS.Curvature.Block
