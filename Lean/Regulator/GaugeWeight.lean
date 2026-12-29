import GaugePaths
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}
open Cells LatticePaths Prediction
variable (P : Grid M h) (U : Field M) {a b : Box}

def Grid.weight (P : Grid M h) (x : Site M) (i : Fin 4) : ℝ :=
  P.height i x / (h : ℝ)

lemma Grid.full (x : Site M) : Full (P.weight x) := by
  have pos : 0 < (h:ℝ) := by exact_mod_cast P.pos
  refine ⟨fun i => ⟨by unfold weight; positivity,?_⟩,?_⟩
  · apply (div_le_one pos).mpr
    exact_mod_cast P.cap i x
  · obtain ⟨i,t⟩ := P.plateau x
    exact ⟨i,by rw [weight,t,div_self pos.ne']⟩

lemma Grid.lip (x y : Site M) (i : Fin 4)
    (u : P.height i x ≤ P.height i y + 1) (v : P.height i y ≤ P.height i x + 1) :
    |P.weight x i - P.weight y i| ≤ 1/(h:ℝ) := by
  have pos : 0 < (h:ℝ) := by exact_mod_cast P.pos
  rw [weight,weight,← sub_div,abs_div,abs_of_pos pos]
  apply div_le_div_of_nonneg_right _ pos.le
  rw [abs_le]
  constructor
  · linarith only [show (P.height i y : ℝ) ≤ P.height i x + 1 by exact_mod_cast v]
  · linarith only [show (P.height i x : ℝ) ≤ P.height i y + 1 by exact_mod_cast u]

lemma compare_weight {u v : SU} (a : s ∈ Set.Icc (0:ℝ) 1) (b : |s-t| ≤ ε)
    (e : op.d u v ≤ r) : ‖s • u.val - t • v.val‖ ≤ r + ε := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (s • v.val) _).trans ?_
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg a.1,← sub_smul,
    norm_smul,Real.norm_eq_abs,compact_unit,mul_one]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) a.2).trans e) b

end
end YMCS.Torus.GaugeCover
