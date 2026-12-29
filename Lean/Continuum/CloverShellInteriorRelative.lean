import CloverShellInteriorSpread
/-! Bound the free link variables uniformly over all accepted transitions, including when expanded about any nearby on-tree center. -/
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

def reach (l : ℕ+) (C B : ℝ) := (2+C)*freeLimit l (radius B) (radius B)

lemma reach_small (l : ℕ+) (C : ℝ) : Tendsto (reach l C) atTop (𝓝 0) := by
  unfold reach
  simpa only [mul_zero] using (relative_limit l).const_mul (2+C)

def NearSpread (T : Field (fine l M)) (V : Field M) (C B : ℝ) :=
  OnTree l M T ∧ ∀ e, op.d (T e) (spread l V e) ≤ C*freeLimit l (radius B) (radius B)

lemma spread_center (l : ℕ+) (V : Field M) (B : ℝ) :
    NearSpread (spread l V) V 0 B := by
  refine ⟨on_spread _ _,fun e => ?_⟩
  rw [op.zero,zero_mul]

lemma relative_coords (l : ℕ+) (a : 0 ≤ C) :
    ∀ᶠ B : ℝ in atTop, ∀ {M : Shape} {U : Field (fine l M)} {V : Field M}
      {T : Field (fine l M)}, (coreCut l M B).accept U V ≠ 0 →
      NearSpread T V C B → ∃ Y : Space2 l M, (∀ i, ‖Y i‖ ≤ 6 * reach l C B) ∧
        displace l M T Y.ofLp = project l M U := by
  obtain ⟨q,h,w⟩ := chord_linear
  filter_upwards [eventually_gt_atTop 1,(reach_small l C).eventually (gt_mem_nhds h)]
    with B b k M U V T u s
  have v := free_pos l b
  have j : 0 < reach l C B := mul_pos (by positivity) v
  obtain ⟨low,_,z⟩ := inside_core u
  apply (w _ j k.le).displacements s.1 (on_project _ _ _)
  intro i
  refine (op.triangle _ (spread l V i) _).trans_lt ?_
  have d : op.d (spread l V i) (T i) = op.d (T i) (spread l V i) := norm_sub_rev _ _
  rw [d,reach]
  linarith only [z.projected low i,s.2 i,v]

end
end YMCS.Torus.Vacuum.Forest
