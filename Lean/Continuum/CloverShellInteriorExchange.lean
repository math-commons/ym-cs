import CloverShellInteriorHistory
/-! The standardized ball comparison persists in the common gauge and allows moving the expansion center. -/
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
open YMCS.Ward.Path YMCS.HighForm.Series

lemma between_spreads (l : ℕ+) (a : 0 ≤ C) :
    ∀ᶠ B : ℝ in atTop, ∀ {M : Shape} {U : Field (fine l M)} {V : Field M}
      {T : Field (fine l M)}, NearSpread U V 1 B →
      NearSpread T V C B → ∃ Y : Space2 l M, (∀ i, ‖Y i‖ ≤ 6 * reach l C B) ∧
        displace l M T Y.ofLp = U := by
  obtain ⟨q,h,w⟩ := chord_linear
  filter_upwards [eventually_gt_atTop 1,(reach_small l C).eventually (gt_mem_nhds h)]
    with B b k M U V T u s
  have v := free_pos l b
  have j : 0 < reach l C B := mul_pos (by positivity) v
  apply (w _ j k.le).displacements s.1 u.1
  intro i
  refine (op.triangle _ (spread l V i) _).trans_lt ?_
  have d : op.d (spread l V i) (T i) = op.d (T i) (spread l V i) := norm_sub_rev _ _
  rw [d,reach]
  linarith only [u.2 i,s.2 i,v]

theorem fit_between (l : ℕ+) (a : 0 ≤ C) (D : ℝ) {L : ℝ} (h : 0 < ε) (z : 0 ≤ L) :
    ∀ᶠ B : ℝ in atTop, ∀ {M : Shape} {U : Field (fine l M)} {V : Field M}
      {T : Field (fine l M)} {P : Space2 l M → ℝ} {Z : Form P} {γ α : ℝ},
      NearSpread U V 1 B → NearSpread T V C B →
      Moment (anchor l M) Z.op γ D →
      Moment (anchor l M) (HighForm.root Z.symm) α L → 0 ≤ γ → 0 ≤ α →
      ∃ X ∈ Window.balls l M (B^ε),
        displace l M T (offset Z (√B)⁻¹ X).ofLp = U := by
  filter_upwards [between_spreads l a,fit_power l C D L h,eventually_gt_atTop 1]
    with B y w u M U V T P Z γ α e g i j da db
  obtain ⟨Y,b,t⟩ := y e g
  have p := inv_pos.mpr (sqrt_pos.mpr (zero_lt_one.trans u))
  have m : 0 ≤ 6 * reach l C B :=
    mul_nonneg (by norm_num) (mul_nonneg (by positivity) (free_pos l u).le)
  obtain ⟨X,s,k⟩ := reverse_whiten i j da db p z m w Y b
  rw [mul_div_cancel_right₀ _ p.ne'] at s
  exact ⟨X,s,by rw [k,t]⟩

lemma tree_near (g : Frames M) (u : (coreCut l M B).accept U V ≠ 0) :
    NearSpread (rotate (carryFrame g U) U) (rotate g V) 1 B := by
  refine ⟨carryFrame_tree g U,fun i => ?_⟩
  rw [one_mul]
  exact carryFrame_spread g u i

end
end YMCS.Torus.Vacuum.Forest
