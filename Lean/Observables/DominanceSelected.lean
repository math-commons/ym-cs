import DominanceLimit

/-!
# Identify the last reflection with a norm in the selected reconstruction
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
variable {α : Type} {φ : Filter α} {G : α → Mesh 1} {H : ℝ}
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

open Dominance (oct Squared Enough)
open Freeze (Supported With law)
open Five.Exterior.Counts (Thermodynamic Ready)
open Five.Exterior.Slab.AlongTime.Pressure (retile)
open Periodic (frozenValue firstVolume)
open Selected (Model)
variable {k t k₀ : ℕ} {σ μ M : ℝ} {q : Fin n → ℝ}
variable {h : Model l r n F ψ R₀}

open InfiniteBox.Frozen (FixedRank)
variable {d₀ : ℕ}

def Batch.magnitude (B : Batch I) (h : Model l r n F ψ R₀) (q : Fin n → ℝ) :=
  ‖h.prepare q (B.vector ψ)‖^2

lemma Batch.magnitude_eq (B : Batch I) (h : Model l r n F ψ R₀) (a : Probability q) :
    (↑(B.magnitude h q):ℂ) =
      ∑ i, ∑ j, B.coeff i * conj (B.coeff j) *
        Choice.reflection (mixture h.S q) (liftWord (B.plan i)) (liftWord (B.plan j)) := by
  have e (i j) := h.inner a (liftWord (B.plan j)) (liftWord (B.plan i))
  simp only [Selected.Model.words] at e
  have eq (x : h.keep q) : (↑(‖x‖^2:ℝ):ℂ) = ⟪x,x⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [magnitude,eq]
  simp only [vector,map_sum,map_smul,
    inner_sum,sum_inner,inner_smul_left,inner_smul_right,Finset.mul_sum,e]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma Batch.Follows.selected (a : B.Follows φ G Y) (p : B.Future)
    (h : Model l r n F ψ R₀) (q₀ : Probability q)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (y : Choice.Converges φ (firstVolume l G) (mixture h.S q)) :
    Tendsto (fun i => (B.duo 2).frozen (B.duoSites (Y i) 2) (G i) l) φ
      (𝓝 (↑(B.magnitude h q):ℂ)) := by
  rw [Batch.magnitude_eq B h q₀]
  simp only [frozen,Fintype.sum_prod_type,duo,mul_assoc]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  rw [liftWord,dif_pos (p.upper i),liftWord,dif_pos (p.upper j)]
  have e := Frozen.first_card h v y ⟨_,_,p.upper i⟩ ⟨_,_,p.upper j⟩ ((a.pair v 2) (i,j))
  exact ((e.const_mul (signAt 2 (B.plan j))).const_mul (conj (B.coeff j))).const_mul (B.coeff i)

theorem Batch.selected_bound [φ.NeBot] (p : B.Positive)
    (h : Model l r n F ψ R₀) (q₀ : Probability q)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (y : Choice.Converges φ (firstVolume l G) (mixture h.S q)) (d : FixedRank φ G l k) :
    (k:ℝ)*B.four.magnitude h q ≤ (r:ℝ)*‖B.eight.limit l‖ := by
  have a := B.follows v
  have e := ((a.pair v 0).pair v 1).selected p.four h q₀ v y
  exact a.sharp v d e p h.scalar

#print axioms Batch.magnitude_eq
#print axioms Batch.Follows.selected
#print axioms Batch.selected_bound

end YMCS.Marked.Corner.Clover
