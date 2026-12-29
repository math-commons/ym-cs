import CloverShellCutTile
/-! Positive and negative clover levels inside the fixed cell. Each unit slice has a signed exponential estimate. -/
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

def wedge (t : ℝ) := min 1 (max 0 t)

lemma wedge_nn (t : ℝ) : 0 ≤ wedge t := le_min zero_le_one (le_max_left _ _)

def band (β : ℝ) (p : Label) (σ : ℝ) (j : ℕ) : Probe where
  f U := wedge (σ * (inserted β p U).re - j)
  pos _ := wedge_nn _
  hi _ := min_le_left _ _
  meas := by
    have c : Continuous (inserted β p) :=
      continuous_const.mul ((feature_cont (n:=1) 0 p).comp inner_cont)
    have b := Complex.continuous_re.comp c
    exact (show Continuous (fun U => wedge (σ * (inserted β p U).re - j)) from
      continuous_const.min (continuous_const.max ((continuous_const.mul b).sub continuous_const))).measurable

lemma band_block (β : ℝ) (p : Label) (σ : ℝ) (j : ℕ) (t : Axis) :
    block 7 t (band β p σ j) := by
  intro U V e
  simp only [band,inserted,in_cell t e]

lemma band_hot (g : 0 < β) (p : Label) {σ : ℝ} (a : |σ| ≤ 1) (j : ℕ) (h : 0 < i) :
    Hot i (j/(2*β)) (band β p σ j) := by
  have w : Wide (board 7 i) := by
    intro d
    rw [board_eq,board_dim (by positivity)]
    omega
  refine ⟨pivot _,fun U e => ?_⟩
  have b : (j:ℝ) ≤ σ * (inserted β p (input U)).re := by
    by_contra! q
    exact e (by simp only [band,wedge,max_eq_left (sub_nonpos.mpr q.le),min_eq_right zero_le_one])
  rw [on_field w] at b
  rw [div_le_iff₀' (by positivity)]
  refine b.trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) a).trans
    ((Complex.abs_re_le_norm _).trans (Y_heat g.le U _ _))

end Unpaired

end YMCS.Marked.Shell
end
