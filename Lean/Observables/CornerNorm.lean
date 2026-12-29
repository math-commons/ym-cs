import CornerTemporal

/-!
# Time separation leaves exactly the stationary squared norm
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Corner.Clover
open Torus Torus.Bridge Torus.Rigid
open Chart Half Reversal
open InfiniteBox InfiniteBox.Discrete
variable {N : Shape} {d e o i j : Axis} {x : Chart.Index} {r s n m l : ℕ}
variable {P : Pattern m} {U V : Input} {f g : Input → ℂ}
variable {w : Mesh 1} {L : Axis → ℕ}

variable {I J : Type} [Fintype I] [Fintype J]
variable {α : Type*} {φ : Filter α} {G : α → Mesh 1} {H : ℝ}
variable {B : Batch I} {X : B.Sites}

variable {Y : α → B.Sites} {D : Period} {a : Plan m} {b : Plan n}
open ThermalBound (Scalar)
open Five.Exterior.Counts (Start)

open InfiniteBox.Space InfiniteBox.Multiples
open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {u v : Period} {T : ℝ}

lemma Batch.gram (B : Batch I) (F : CommonTime.Flow E) (ψ : StateWord → E) :
    (↑(‖B.part F ψ‖^2:ℝ):ℂ) =
      ∑ i, ∑ j, B.coeff i * conj (B.coeff j) *
        ⟪ψ (liftWord (B.plan j)),vacuumPart F (ψ (liftWord (B.plan i)))⟫_ℂ := by
  have a := Inertia.entry_proj F (B.vector ψ) 0
  rw [F.start] at a
  rw [part,← a]
  simp only [vector,map_sum,map_smul,inner_sum,sum_inner,inner_smul_left,inner_smul_right,
    Finset.mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Batch.temporal (s : Scalar l r) (g : Theory l F ψ) (h : B.Future) :
    Tendsto (fun t => ((B.slide (axis 2 t)).duo 2).limit l) atTop
      (𝓝 (↑(‖B.part F ψ‖^2:ℝ):ℂ)) := by
  rw [B.gram]
  simp only [limit,duo,slide,Fintype.sum_prod_type,sign_shift,mul_assoc]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact ((Clover.temporal s g (h.upper i) (h.upper j)).const_mul _).const_mul _

theorem Batch.octet (s : Scalar l r) (g : Theory l F ψ) (h : B.Positive) :
    Tendsto (fun t => ‖(B.slide (axis 2 t)).eight.limit l‖) atTop
      (𝓝 (‖B.four.part F ψ‖^2)) := by
  have a := (Batch.temporal s g (B:=B.four) h.four).norm
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at a
  simp only [eight,four,duo_slide _ (by decide : (0:Axis) ≠ 2),
    duo_slide _ (by decide : (1:Axis) ≠ 2)]
  exact a

#print axioms Batch.gram
#print axioms Batch.temporal
#print axioms Batch.octet

end YMCS.Marked.Corner.Clover
