import SeamHalf
/-!
# Choosing an interior pair with a small link-reflected square
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Physical
namespace Seam
variable {Y : Probe N} {F G : Test N} {a r : ℝ}
variable {cut : SiteCut.Cut N}
variable {t : Date cut}

lemma choose_interior {H : ℕ} {f : ℕ → ℝ} (d : 0 < δ) (z : 0 ≤ C)
    (a : ∑ j ∈ range H, f j ≤ H * (δ/2))
    (b : ∀ j, -C ≤ f j) (u : 4*(δ+C) < H*(δ/2)) :
    ∃ j, 1 ≤ j ∧ j+3 < H ∧ f j ≤ δ := by
  let E : Finset ℕ := {0,H-3,H-2,H-1}
  have e : E.card ≤ 4 := by
    unfold E
    exact le_trans (card_insert_le _ _) (Nat.succ_le_succ (le_trans (card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (card_insert_le _ _) (by simp)))))
  by_contra! q
  have y (j : ℕ) (g : j ∈ range H) :
      δ ≤ f j + (if j ∈ E then δ+C else 0) := by
    split
    · linarith only [b j]
    next p =>
      rw [mem_range] at g
      simp only [E,mem_insert,mem_singleton,not_or] at p
      rw [add_zero]
      exact (q j (by omega) (by omega)).le
  have t := sum_le_sum y
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul] at t
  have s : (((range H).filter fun j => j ∈ E).card:ℝ) ≤ 4 := by
    exact_mod_cast (card_le_card (show (range H).filter (fun j => j ∈ E) ⊆ E
      from fun i h => (mem_filter.mp h).2)).trans e
  linarith only [t,a,u,mul_le_mul_of_nonneg_right s (add_nonneg d.le z)]

lemma choose_date (cut : SiteCut.Cut N) (β : ℝ) (k : ℤ)
    (d : 0 < δ) (z : 0 ≤ C) (a : variance N β k ≤ δ/8)
    (b : ∀ t, -C ≤ lag cut β k t) (u : 4*(δ+C) < cut.width*(δ/2)) :
    ∃ j : ℕ, 1 ≤ j ∧ j+3 < cut.width ∧ lag cut β k j ≤ δ := by
  refine choose_interior d z ?_ (fun j => b j) u
  rw [half_identity]
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) cut.width)]

#print axioms choose_interior
#print axioms choose_date

end Seam

end YMCS.Marked.FiniteLevel.Flow
