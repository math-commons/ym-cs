import CornerPolar

/-!
# All growing periodic limits factor through the same stationary subspace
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
variable {z : ℂ}
variable {V₀ : Ultrafilter α} {φ₀ : Filter α}
open scoped ComplexOrder

open InfiniteBox.Choice (sumAt Converges reflection)
open InfiniteBox.Quantized (rows)
variable {R : Fin m → StateWord} {c₀ : Fin m → ℂ} {χ : StateWord → ℂ}
variable {Z : α → Fin m → Axis → ℤ}

open InfiniteBox.Choice (RepresentsLaw tests density density_own read_row row_tends Probability mixture)
variable {D₀ : E →ₗ[ℂ] ℂ} {S : Sectors F ψ R₀ n}

lemma Growing.unit [φ.NeBot] (v : Converges φ (fun i => sample l (G i)) χ) : χ empty = 1 :=
  tendsto_nhds_unique (v empty) (tendsto_const_nhds.congr fun _ => (sample_unit ..).symm)

lemma Growing.null [φ.NeBot] (g : Growing φ G) (s : Scalar l r) (t : Theory l F ψ)
    (e : Represents F ψ R₀) (v : Converges φ (fun i => sample l (G i)) χ)
    (b : FourStrip.linear c₀ (Quantized.rows F ψ R) = 0) : sumAt c₀ R χ = 0 := by
  rw [← list_part] at b
  have a := ((listBatch R c₀).follows g.1).zero s t e g (list_future ..) b
  simp only [list_eval] at a
  exact tendsto_nhds_unique (tendsto_finsetSum _ (fun i _ => (v (R i)).const_mul _)) a

lemma Growing.linear [φ.NeBot] (g : Growing φ G) (s : Scalar l r) (t : Theory l F ψ)
    (e : Represents F ψ R₀) (v : Converges φ (fun i => sample l (G i)) χ) {x : StateWord}
    (b : FourStrip.linear c₀ (Quantized.rows F ψ R) = vacuumPart F (ψ x)) :
    sumAt c₀ R χ = χ x := by
  let W : Fin (m+1) → StateWord := Fin.cons x R
  let c : Fin (m+1) → ℂ := Fin.cons (-1) c₀
  have a : FourStrip.linear c (Quantized.rows F ψ W) = 0 := by
    simp only [FourStrip.linear,Fin.sum_univ_succ,c,W,Quantized.rows,Fin.cons_zero,Fin.cons_succ,
      neg_smul,one_smul]
    exact neg_add_eq_zero.mpr b.symm
  have y := g.null s t e v a
  simp only [sumAt,Fin.sum_univ_succ,c,W,Fin.cons_zero,Fin.cons_succ,neg_mul,one_mul] at y
  exact neg_add_eq_zero.mp y |>.symm


theorem Growing.functional [φ.NeBot] (g : Growing φ G) (s : Scalar l r) (t : Theory l F ψ)
    (e : Represents F ψ R₀) (v : Converges φ (fun i => sample l (G i)) χ) :
    ∃ D : E →ₗ[ℂ] ℂ, RepresentsLaw F ψ D χ ∧ D (ψ empty) = 1 := by
  obtain ⟨R,b⟩ := tests s t
  obtain ⟨D,u⟩ := b.extend χ
  have z : RepresentsLaw F ψ D χ := by
    intro x
    obtain ⟨_,w⟩ := b.2 _ (Space.vac_fixed F (ψ x))
    rw [← w,← g.linear s t e v w]
    simp only [FourStrip.linear,sumAt,map_sum,map_smul,smul_eq_mul,Quantized.rows,u]
  refine ⟨D,z,?_⟩
  have w := z empty
  rw [(Space.vac_proj _ _).mpr t.vacuum.2,Growing.unit v] at w
  exact w

#print axioms Growing.unit
#print axioms Growing.null
#print axioms Growing.linear
#print axioms Growing.functional

end YMCS.Marked.Corner.Clover
