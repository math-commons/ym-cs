import CloverShellCoarseInsert
/-! A quantitative bound for the change in normalized coordinates, with all integer lifts retained. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

lemma ratio_move {x y m b j : ℝ} (p : 0 < m) (a : 0 ≤ x) (c : x ≤ m)
    (h : x ≤ y) (u : y ≤ x+j) (v : m ≤ b) (w : b ≤ m+j) :
    |y/b-x/m| ≤ j/b := by
  have l : 0 < b := p.trans_le v
  apply abs_le.mpr
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left w a, mul_le_mul_of_nonneg_left h p.le,
      mul_le_mul_of_nonneg_right c (show 0 ≤ j by linarith)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left u p.le, mul_le_mul_of_nonneg_left v a]

theorem fraction_move (o : Observation 1 n) (y : Site o.grid.sides) (j : ℕ)
    (k : Fin n) (d : Axis) :
    |(Torus.sample (insertRows o y j)).2 k d - (Torus.sample o).2 k d| ≤
      o.grid.a*j / lengths (stretch o.grid j) d := by
  obtain ⟨a,b⟩ := shifted_bounds o y j k d
  rw [lengths,show (stretch o.grid j).a = o.grid.a from rfl,mul_div_mul_left _ _ o.grid.pos.ne']
  simp only [Torus.sample,show (insertRows o y j).turns = o.turns from rfl,add_sub_add_right_eq_sub]
  refine ratio_move (by exact_mod_cast (o.grid.sides d).pos) (by positivity)
    (by exact_mod_cast (o.node k d).val_lt.le) (by exact_mod_cast a) (by exact_mod_cast b) ?_ ?_
  · change ((o.grid.sides d).val:ℝ) ≤ (((stretch o.grid j).sides d).val:ℝ)
    rw [stretch_len]
    exact_mod_cast Nat.le_add_right _ _
  change (((stretch o.grid j).sides d).val:ℝ) ≤ (o.grid.sides d).val + (j:ℝ)
  rw [stretch_len]
  split <;> push_cast <;> simp
end Unpaired

end YMCS.Marked.Shell
end
