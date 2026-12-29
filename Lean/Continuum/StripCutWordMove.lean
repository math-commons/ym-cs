import StripCutWordCap
import StripCutMixFreeRows
/-! Normalize one factor of the leading eigenvalue per occupied slice and pad both ordered indices with zeros. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

open Matrix
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {P : Mat H.J}
variable {d : ℕ}

def move (H : Panel) (d : ℕ) (P : Mat H.J) : MatrixEntries :=
  fun i => block H P i / ((raw H 0 ^ (d+1) : ℝ) : ℂ)

lemma move_norm (H : Panel) (d : ℕ) (P : Mat H.J) (i : ℕ × ℕ) :
    ‖move H d P i‖^2 = ‖block H P i‖^2 / (raw H 0 ^ (d+1))^2 := by
  rw [move,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma block_cap (p : Cap P (raw H 0 ^ (d+1))) :
    Bounded (block H P) ((raw H 0 ^ (d+1))^2) := by
  have s (i : ℕ) : HasSum (fun j => ‖block H P (j,i)‖^2)
      (∑ j ∈ range (Fintype.card H.J), ‖block H P (j,i)‖^2) :=
    hasSum_sum_of_ne_finset_zero fun j k => by
      simp [block,show ¬ j < Fintype.card H.J from fun h => k (mem_range.mpr h)]
  refine ⟨fun i => (s i).summable,fun i => ?_⟩
  rw [(s i).tsum_eq,← Fin.sum_univ_eq_sum_range]
  by_cases h : i < Fintype.card H.J
  · have v := p.column (listing H ⟨i,h⟩)
    rw [← Equiv.sum_comp (listing H) (fun j => ‖rotate H P j (listing H ⟨i,h⟩)‖^2)] at v
    simpa only [block,Fin.isLt,dif_pos,h,Fin.eta] using v
  simp [block,h]
  exact sq_nonneg _

theorem move_bound (p : Cap P (raw H 0 ^ (d+1))) :
    Bounded (move H d P) 1 := by
  have b := block_cap p
  unfold Bounded Columns
  simp_rw [move_norm]
  refine ⟨fun i => (b.1 i).div_const _,fun i => ?_⟩
  rw [tsum_div_const]
  rcases (sq_nonneg (raw H 0 ^ (d+1))).eq_or_lt with e|h
  · rw [← e,div_zero]; norm_num
  exact (div_le_one h).mpr (b.2 _)


lemma move_both (p : Cap P (raw H 0 ^ (d+1))) (q : Cap Pᴴ (raw H 0 ^ (d+1))) :
    TwoSided (move H d P) 1 := by
  have l : (rotate H P)ᴴ = rotate H Pᴴ := by
    simp [rotate,Matrix.mul_assoc]
  have m (i j : ℕ) : ‖flipEntry (move H d P) (i,j)‖ = ‖move H d Pᴴ (i,j)‖ := by
    simp only [flipEntry,move,Prod.swap_prod_mk,norm_div,block]
    by_cases a : i < Fintype.card H.J <;> by_cases b : j < Fintype.card H.J <;>
      simp [a,b,← l]
  refine ⟨move_bound p,?_⟩
  unfold Bounded Columns
  simp_rw [m]
  exact move_bound q

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
