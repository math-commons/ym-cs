import DoubleVariation
import DoubleModes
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

variable (a : Double M N) (p : Slice.Free l N ≃ Slice.Free l M × Bool)
  (hp : ∀ i, (p i).1 = a.slot i)

def flip (i : Slice.Free l N) : Slice.Free l N := p.symm ((p i).1, !(p i).2)

def exchange : Space2 l N →ₗ[ℝ] Space2 l N where
  toFun y := WithLp.toLp 2 (y.ofLp ∘ flip p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxHeartbeats 400000 in
include hp in
theorem Double.chart : DoubleChart (a.diagonalMap l) (exchange p) := by
  constructor
  · intro x
    apply PiLp.ext
    intro i
    change x (a.slot (flip p i)) = x (a.slot i)
    rw [← hp,← hp,flip,Equiv.apply_symm_apply]
  · intro y
    refine ⟨WithLp.toLp 2 (fun i => y (p.symm (i,false)) + y (p.symm (i,true))),?_⟩
    apply PiLp.ext
    intro i
    change y (p.symm (a.slot i,false)) + y (p.symm (a.slot i,true)) = y i + y (flip p i)
    obtain ⟨⟨j,v⟩,rfl⟩ := p.symm.surjective i
    cases v <;> simp [flip,← hp,add_comm]
  · intro x z
    rw [PiLp.inner_apply,PiLp.inner_apply,← Equiv.sum_comp p.symm,Fintype.sum_prod_type,
      mul_sum]
    apply sum_congr rfl
    intro i _
    change ∑ j, inner ℝ (x (a.slot (p.symm (i,j)))) (z (a.slot (p.symm (i,j)))) =
      2*inner ℝ (x i) (z i)
    simp [← hp,two_mul]
  · intro x y
    rw [PiLp.inner_apply,PiLp.inner_apply,← Equiv.sum_comp p.symm,← Equiv.sum_comp p.symm
      (fun i => inner ℝ (a.diagonalMap l x i) (y i))]
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    change ∑ j, inner ℝ (x (a.slot (p.symm (i,j)))) (y (flip p (p.symm (i,j)))) =
      ∑ j, inner ℝ (x (a.slot (p.symm (i,j)))) (y (p.symm (i,j)))
    simp only [Fintype.sum_bool,flip,← hp,Equiv.apply_symm_apply,Bool.not_true,Bool.not_false]
    exact add_comm _ _

end Repeated

end
end YMCS.Torus.Vacuum.Forest
