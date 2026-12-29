import CornerSlide

/-!
# The projected limit for every finite linear combination of reflected spatial pairs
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

lemma Batch.mixed (B : Batch I) (d : Axis) (F : CommonTime.Flow E)
    (ψ : StateWord → E) (R₀ : E →L[ℂ] E →L[ℂ] E) :
    R₀ (B.part F ψ) ((B.back d).part F ψ) =
      ∑ i, ∑ j, (B.coeff i * conj (B.coeff j) * signAt d (B.plan j)) •
        R₀ (vacuumPart F (ψ (liftWord (B.plan i))))
          (vacuumPart F (ψ (liftWord (mirrorPlan d (B.plan j))))) := by
  rw [part_sum,part_sum,map_sum R₀,_root_.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [back,map_smul,_root_.smul_apply,smul_smul]
  rw [mul_comm _ (B.coeff i),mul_assoc]

theorem Batch.spatial (s : Scalar l r) (g : Theory l F ψ) (e : Represents F ψ R₀)
    (h : B.Future) (v : d ≠ 2) :
    Tendsto (fun t => ((B.slide (axis d t)).duo d).part F ψ) atTop
      (𝓝 (R₀ (B.part F ψ) ((B.back d).part F ψ))) := by
  rw [B.mixed]
  simp only [part_sum,Fintype.sum_prod_type,duo,slide,signAt]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact tendsto_const_nhds.smul (opposite s g e (h.upper i) (h.upper j) v)

#print axioms Batch.mixed
#print axioms Batch.spatial

end YMCS.Marked.Corner.Clover
