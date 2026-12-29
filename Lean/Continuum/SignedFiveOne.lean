import SignedFiveClover
/-! Independently cut and renormalize the physical and reference lattices. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {v u c l : ℝ} {q : Mesh 1}

def gatedFirst (k : ℤ) (m : ℕ) (v : ℝ) (o : Mesh 1) :=
  ((keptMean o.sides (beta 1 o.a) k m v (diag 0)).re -
    (keptMean (cube o.ref) (beta 1 o.a) k m v (diag 0)).re) / o.a^3

lemma one_error (a : LocalCut q.sides (beta 1 q.a) k r m v u)
    (b : LocalCut (cube q.ref) (beta 1 q.a) k r m v u) (d : 7 ≤ r)
    (h : Wide q.sides) (s : Wide (cube q.ref)) :
    |gatedFirst k m v q - firstReal k q| ≤ 12*u*beta 1 q.a / q.a^3 := by
  rw [gatedFirst,firstReal,← sub_div,abs_div,abs_of_pos (pow_pos q.pos _),sub_sub_sub_comm,
    ← Complex.sub_re,← Complex.sub_re]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (pow_pos q.pos _).le
  refine (add_le_add ((Complex.abs_re_le_norm _).trans (a.mean d h (beta_pos q) _ 0))
    ((Complex.abs_re_le_norm _).trans (b.mean d s (beta_pos q) _ 0))).trans_eq ?_
  ring

theorem diagonal_rate (k : ℤ) (h : L ∈ sizes) (m : ℕ) (p : 0 < l) (d : 0 < c)
    (j : ℕ) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ v : ℝ, c * MarkFlow.radius (beta 1 o.a/l) ≤ v →
      |gatedFirst k m v o - firstReal k o| ≤ 48*o.a^(j+1) := by
  have x := local_window k h (LogVolume.fixed L (m+7)) p d (j+4)
  have y := local_window k (L:=fun _ => 1) (fun _ => zero_lt_one)
    (LogVolume.fixed _ (m+7)) p d (j+4)
  filter_upwards [x,(ref_grid_limit L).eventually y,wide_eventually h,ref_wide L] with o g f t r v b
  refine (one_error (g m (by omega) v b) (f m (by omega) v b) (by omega) t r).trans_eq ?_
  have a := o.pos
  rw [beta,mul_one,show j+4+1=j+1+4 by omega,pow_add _ (j+1)]
  field_simp
  norm_num

end YMCS.Marked.Shell.LocalPhase
end
