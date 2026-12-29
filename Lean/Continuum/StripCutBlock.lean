import StripCutCap
/-! Padded one-step matrix entries in the sorted basis. The bound is independent of lattice size and of the polynomial degree. -/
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
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

open Matrix
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {P : Mat H.J}

def block (H : Panel) (P : Mat H.J) (i : ℕ × ℕ) : ℂ :=
  if a : i.1 < Fintype.card H.J then
    if b : i.2 < Fintype.card H.J then
      rotate H P (listing H ⟨i.1,a⟩) (listing H ⟨i.2,b⟩)
    else 0
  else 0

def transmit (H : Panel) (P : Mat H.J) : MatrixEntries :=
  fun i => block H P i / (raw H 0 : ℂ)

lemma transmit_norm (H : Panel) (P : Mat H.J) (i : ℕ × ℕ) :
    ‖transmit H P i‖^2 = ‖block H P i‖^2 / (raw H 0)^2 := by
  rw [transmit,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma block_bound (p : P.PosSemidef) (q : (H.T-P).PosSemidef) :
    Bounded (block H P) ((raw H 0)^2) := by
  have s (i : ℕ) : HasSum (fun j => ‖block H P (j,i)‖^2)
      (∑ j ∈ range (Fintype.card H.J), ‖block H P (j,i)‖^2) :=
    hasSum_sum_of_ne_finset_zero fun j k => by
      simp [block,show ¬ j < Fintype.card H.J from fun h => k (mem_range.mpr h)]
  refine ⟨fun i => (s i).summable,fun i => ?_⟩
  rw [(s i).tsum_eq,← Fin.sum_univ_eq_sum_range]
  by_cases h : i < Fintype.card H.J
  · have v := cap_column p q (listing H ⟨i,h⟩)
    rw [← Equiv.sum_comp (listing H) (fun j => ‖rotate H P j (listing H ⟨i,h⟩)‖^2)] at v
    simpa only [block,Fin.isLt,dif_pos,h,Fin.eta] using v
  simp [block,h]
  exact sq_nonneg _

theorem transmit_bound (p : P.PosSemidef) (q : (H.T-P).PosSemidef) :
    Bounded (transmit H P) 1 := by
  have b := block_bound p q
  unfold Bounded Columns
  simp_rw [transmit_norm]
  refine ⟨fun i => (b.1 i).div_const _,fun i => ?_⟩
  rw [tsum_div_const]
  rcases (sq_nonneg (raw H 0)).eq_or_lt with e|h
  · rw [← e,div_zero]; norm_num
  exact (div_le_one h).mpr (b.2 _)

lemma reads_pos {β : ℝ} {A B : ℕ} {k : ℤ} (p : 0 ≤ β) (u : Reads H β k A B j) :
    0 < raw H 0 := by
  by_contra! h
  have a (i : H.J) : (basis H).e i = 0 :=
    le_antisymm ((max_raw H i).trans h) ((basis H).nn _)
  have b := u 1 one_pos
  rw [(basis H).trace,Complex.ofReal_inj] at b
  simp only [a,pow_one,sum_const_zero] at b
  exact (signed_pos p _ _ _).ne b

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
