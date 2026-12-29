import Whitened
import DisplacedCharge

open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice
open Prediction Cells Schur.Estimate LatticePaths
open scoped Classical
noncomputable section
variable (l : ℕ+) (M : Shape)

open HighForm
variable {l M}
structure Form (F : Space2 l M → ℝ) where
  op : Space2 l M →ₗ[ℝ] Space2 l M
  symm : op.IsSymmetric
  positive : Positive op
  second : Second F op

def offset {F : Space2 l M → ℝ} (W : Form F) (t : ℝ) (X : Modes l M) :=
  t • root W.symm (WithLp.toLp 2 X : Space2 l M)

lemma form_square {F : Space2 l M → ℝ} (W : Form F) (t : ℝ) (X : Modes l M) :
    inner ℝ (W.op (offset W t X)) (offset W t X) =
      t^2 * ‖(WithLp.toLp 2 X : Space2 l M)‖^2 := by
  rw [offset,map_smul,real_inner_smul_left,real_inner_smul_right,
    normalize W.symm W.positive,pow_two t,mul_assoc]

variable {τ : ℝ} {F : Field (fine l M) → ℝ} {V : Field M}
    {U : Field (fine l M)} {g : Frames M}
    (W : Form (bare l M τ F V U))
    (W' : Form (bare l M τ F (rotate g V) (rotate (expand l M g) U)))
    (h : Previous F U g)

include h
theorem offset_pair (t : ℝ) (X : Modes l M) :
    offset W' t (fun i => high l M g i (X i)) =
    change l M g (offset W t X) := by
  have e := transfer W.symm W'.symm W.second W'.second (cost_pair h)
    (WithLp.toLp 2 X : Space2 l M)
  rw [offset,offset,map_smul,← e]
  rfl

theorem displaced_pair (t : ℝ) (X : Modes l M) :
    displace l M (rotate (expand l M g) U)
      (offset W' t (fun i => high l M g i (X i))).ofLp =
    rotate (expand l M g) (displace l M U (offset W t X).ofLp) := by
  rw [offset_pair W W' h]
  exact raw g _

end
end YMCS.Torus.Vacuum.Slice
