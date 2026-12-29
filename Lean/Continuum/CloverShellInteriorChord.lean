import CloverShellInteriorSmall
/-! Quantitative inverse exponential coordinates and the exact common interior of the field and heat masks. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.Marked.Shell.MarkFlow (radius radius_zero radius_nn coreCut)
variable {U : Field (fine l M)} {V : Field M} {δ ε : ℝ}

lemma chord_linear : ∃ q : ℝ, 0 < q ∧ ∀ r : ℝ, 0 < r → r ≤ q → Chord r (6*r) := by
  obtain ⟨q,h,v⟩ := Fold.log_room
  refine ⟨q,h,?_⟩
  intro r p a g y
  obtain ⟨e,m⟩ := v g (y.trans_le a)
  refine ⟨WithLp.toLp 2 (Angular.angle g),?_,e⟩
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ 6*r)
  rw [EuclideanSpace.norm_sq_eq]
  have b (i : Axis) : ‖Angular.angle g i‖^2 ≤ (2*r)^2 := by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((m i).trans (by linarith only [y])) _
  refine le_trans (b := ∑ _ : Axis, (2*r)^2) (sum_le_sum (fun i _ => b i)) ?_
  rw [Fin.sum_univ_three]
  nlinarith

lemma inside_core (e : (coreCut l M B).accept U V ≠ 0) :
    flat (radius B) U ∧ flat (radius B) V ∧ LowNoise U V (radius B) := by
  change (if U ∈ Laws.flatSet _ (radius B) ∧ V ∈ Laws.flatSet _ (radius B) then
    (guardNoise l M (radius B)).accept U V else 0) ≠ 0 at e
  split at e
  · next a =>
    refine ⟨a.1,a.2,?_⟩
    unfold guardNoise at e
    simp only at e
    split at e
    · assumption
    exact False.elim (e rfl)
  exact False.elim (e rfl)

end
end YMCS.Torus.Vacuum.Forest
