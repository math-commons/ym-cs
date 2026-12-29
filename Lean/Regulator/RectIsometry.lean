import SheetHessian
import RectFiber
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
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}
open YMCS.HighForm
variable {a : Rect M N} (g : Translation a)

def Translation.permute (l : ℕ+) : Space2 l N →ₗ[ℝ] Space2 l N where
  toFun y := WithLp.toLp 2 (y.ofLp ∘ g.alias l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma Translation.onto (l : ℕ+) : Function.Surjective (g.permute l) := by
  intro x
  refine ⟨WithLp.toLp 2 (x.ofLp ∘ (g.alias l).symm),?_⟩
  apply PiLp.ext
  intro i
  change x ((g.alias l).symm (g.alias l i)) = x i
  rw [Equiv.symm_apply_apply]

lemma Translation.isometry (x y : Space2 l N) :
    inner ℝ (g.permute l x) (g.permute l y) = inner ℝ x y := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact (g.alias l).sum_comp fun i => inner ℝ (x i) (y i)

lemma Translation.constant (x : Space2 l M) :
    g.permute l (a.diagonalMap l x) = a.diagonalMap l x := by
  apply PiLp.ext
  intro i
  exact congrArg x.ofLp (g.slot_same i)

variable (a)

lemma Rect.diagonal_inner (x z : Space2 l M) :
    inner ℝ (a.diagonalMap l x) (a.diagonalMap l z) = a.degree*inner ℝ x z := by
  obtain ⟨p,hp⟩ := a.modes l
  rw [PiLp.inner_apply,PiLp.inner_apply,← Equiv.sum_comp p.symm,Fintype.sum_prod_type,
    mul_sum]
  apply sum_congr rfl
  intro i _
  change ∑ j, inner ℝ (x (a.slot (p.symm (i,j)))) (z (a.slot (p.symm (i,j)))) =
    a.degree*inner ℝ (x i) (z i)
  simp [← hp,nsmul_eq_mul,show Fintype.card (a.finer l).Sheets = a.degree from a.finer_degree l]

lemma Rect.fixed_modes (x : Space2 l N) (h : ∀ w : Translation a, w.permute l x = x) :
    ∃ y, x = a.diagonalMap l y := by
  obtain ⟨p,hp⟩ := a.modes l
  refine ⟨WithLp.toLp 2 (fun i => x (p.symm (i,0))),?_⟩
  apply PiLp.ext
  intro i
  obtain ⟨w,e⟩ := a.transitive (i := i) (j := p.symm (a.slot i,0)) (by
    rw [← hp (p.symm _),Equiv.apply_symm_apply])
  change x i = x (p.symm (a.slot i,0))
  rw [← e]
  exact congrArg (fun v : Space2 l N => v i) (h w).symm

end Repeated

end
end YMCS.Torus.Vacuum.Forest
