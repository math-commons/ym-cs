import LocalProfile
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison Cells Prediction Schur.Estimate LatticePaths
open YMCS.RootCount YMCS.Vertices YMCS.OutputRow YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.HighForm.Series
noncomputable section
variable {M N : Shape} {l : ℕ+} {s τ t r m H C q : ℝ} {P : Parameters}
    {Y : Laws M} {J : Laws (fine l M)} {D : Window l M}
    {A : Field (fine l M) → ℝ} {V : Field M} {U : Field (fine l M)}
    {W : Form (Slice.bare l M τ A V U)}

open scoped Matrix.Norms.L2Operator
variable {α δ L ε : ℝ} {T : Profile (fine l M)}

theorem row_offset (p : 0 < t) (a : 0 ≤ α)
    (h : Moment (anchor l M) (HighForm.root W.symm) α L)
    {X : Modes l M} (j : X ∈ Window.balls l M (δ/t)) (i : Free l M) :
    ‖offset W t X i‖ ≤ L*δ := by
  rw [Slice.offset,← map_smul]
  refine h _ _ _ fun k => ?_
  rw [PiLp.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos p]
  have v : t*‖X k‖ ≤ δ := (le_div_iff₀' p).mp (j k)
  exact v.trans (le_mul_of_one_le_left ((mul_nonneg p.le (norm_nonneg _)).trans v)
    (Real.one_le_exp_iff.mpr (mul_nonneg a dist_nonneg)))

theorem link_move (a : 0 ≤ ε) (X : Modes l M) (h : ∀ i, ‖offset W t X i‖ ≤ ε)
    (g : Frames (fine l M)) (e : Site (fine l M) × Axis) :
    op.d (rotate g (moved W t X) e) (rotate g U e) ≤ ε := by
  rw [frame_d,moved,displace]
  split
  · simpa only [op.zero] using a
  next z =>
    let u := offset W t X ⟨e,z⟩
    have y : (op.d (Colour.move u) 1)^2 = 2*defect (Colour.move u) := wilson_norm _
    have x : ‖u‖ ≤ ε := h _
    have d : op.d (Colour.move u) 1 ≤ ε := by
      nlinarith only [y,move_charge u,a,pow_le_pow_left₀ (norm_nonneg _) x 2]
    simpa only [one_mul] using (op.right (U e) (Colour.move u) 1).trans_le d

/-- One arbitrary fine frame at the center. A nonlocal inverse
root is allowed. There is no factor for the number of links. -/
def reserved (T : Profile (fine l M)) (W : Form (Slice.bare l M τ A V U))
    (g : Frames (fine l M)) (c : Small r (rotate g U))
    (v : ∀ Z, Small (r+L*δ) Z → Z ∈ T.Q)
    (p : 0 < t) (a : 0 ≤ α) (e : 0 ≤ L*δ)
    (h : Moment (anchor l M) (HighForm.root W.symm) α L) :
    Pull T W t (δ/t) where
  center := rotate g U
  input X := rotate g (moved W t X)
  base := ⟨v _ (small_mono c (le_add_of_nonneg_right e)),g,rfl⟩
  fits X x := by
    refine ⟨v _ ?_,g,rfl⟩
    intro i
    have m := link_move e X (row_offset p a h x) g i
    exact lt_of_le_of_lt (op.triangle _ (rotate g U i) _)
      ((add_lt_add_of_le_of_lt m (c i)).trans_eq (add_comm _ _))

end
end YMCS.Torus.Vacuum.Forest
