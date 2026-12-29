import PackBound
/-!
# Many nearly orthogonal translates force the common diagonal to vanish
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Packing
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange Padding
open scoped Matrix.Norms.Frobenius
variable {N : Shape} {a b j r s l n m t u v : ℕ} {β : ℝ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}


variable {α : Type} {U : Filter α} {P C K : ℝ} {D : α → ℝ}

/-- The packing cost is fixed before the number of translates is chosen.
No uniformity in that number is needed for the limit of an off-diagonal entry. -/
def Many (U : Filter α) (D : α → ℝ) (K : ℝ) :=
  ∀ m : ℕ, 0 < m → ∃ W : α → Fin m → Fin m → ℂ,
    (∀ᶠ x in U, 0 ≤ D x ∧ (∀ i, W x i i = D x) ∧
      totalDiag (W x) ^ 2 ≤ K * sumSize (W x)) ∧
    ∀ i j, i ≠ j → Tendsto (fun x => W x i j) U (𝓝 0)

theorem of_short
    (p : 0 ≤ P)
    (h : ∀ m : ℕ, 0 < m → ∃ V W : α → Fin m → Fin m → ℂ,
      (∀ᶠ x in U, 0 ≤ D x ∧ (∀ i, W x i i = D x) ∧
        (∀ i j, ‖V x i j‖ ≤ C) ∧ permits P (V x) (W x)) ∧
      ∀ i j, i ≠ j → Tendsto (fun x => W x i j) U (𝓝 0)) :
    Many U D (P*C) := by
  intro m hm
  obtain ⟨V,W,q,r⟩ := h m hm
  refine ⟨W,?_,r⟩
  filter_upwards [q] with x a
  exact ⟨a.1,a.2.1,a.2.2.2.bound p a.2.2.1⟩

lemma diagonal_small {y z : ℝ} (p : 0 ≤ K) (h : y^2 ≤ K * (y+z))
    (t : K*z < 1) : y ≤ K+1 := by
  by_contra! q
  have a : 1 < y-K := by linarith
  have b : 1 < y := by linarith
  have e := mul_lt_mul_of_pos_right a (show 0 < y by linarith)
  nlinarith

theorem Many.small (h : Many U D K) (p : 0 ≤ K) (o : 0 < m) :
    ∀ᶠ x in U, m * D x ≤ K+1 := by
  obtain ⟨W,q,r⟩ := h m o
  have s := (outside_zero r).const_mul K
  rw [mul_zero] at s
  filter_upwards [q,s.eventually (gt_mem_nhds one_pos)] with x a b
  have y := a.2.2
  rw [spread_mix _ _ a.2.1,split_size _ _ a.1 a.2.1,Fintype.card_fin] at y
  exact diagonal_small p y b

theorem Many.vanish (h : Many U D K) (p : 0 ≤ K) :
    Tendsto D U (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨m,v⟩ := exists_nat_gt ((K+1)/ε)
  have a : (0:ℝ) < m := lt_trans (by positivity) v
  have o : 0 < m := by exact_mod_cast a
  obtain ⟨W,q,_⟩ := h m o
  filter_upwards [q,h.small p o] with x b c
  rw [Real.dist_eq,sub_zero,abs_of_nonneg b.1]
  exact (mul_lt_mul_iff_right₀ a).mp (c.trans_lt ((div_lt_iff₀ e).mp v))

#print axioms of_short
#print axioms diagonal_small
#print axioms Many.small
#print axioms Many.vanish
end YMCS.Marked.FiniteLevel.Packing
