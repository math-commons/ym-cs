import JetQuadraticMask
/-!
# Leading inherited scalar as a quadratic one-body insertion
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace YMCS.Curvature.Jet
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep Torus Torus.Vacuum
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    {n : ℕ} (j : Fin n ↪ ι) (tag : α → Option (Fin n)) (v : α → ℂ)
    (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (hit : Support V j tag)

include row

theorem mean_support (g : ∀ a, tag a ≠ none → V.p a = 1 → v a = 0 ∨ V.coeff a = 0)
    (i : Fin n) (m : α →₀ ℕ) (d : highOrder V m = 2)
    (live : LocalTag.series V (twice P s) j tag volume i v m ≠ 0) :
    ∀ a ∈ m.support, tag a ≠ none ∧ V.p a = 2 := by
  have hx := (at_tag j {i} i).mpr (mem_singleton_self _)
  unfold LocalTag.series LinearTag.one LinearTag.value at live
  split at live
  next t =>
    rw [← WilsonLoop.Marked.High.jet_eq V P s volume Slice.triple_dim row hx] at live
    have ord (a) (ha : a ∈ m.support) (p : tag a ≠ none) : 2 ≤ V.p a := by
      have u := V.pos a
      by_contra! b
      rcases g a p (by omega) with z|z
      · apply (left_ne_zero_of_mul live : power v m ≠ 0)
        unfold power Finsupp.prod
        exact prod_eq_zero ha (by simp only [z,zero_pow (Finsupp.mem_support_iff.mp ha)])
      exact (right_ne_zero_of_mul live) (erase_zero V P s volume Slice.triple_dim row hx ha z)
    intro a ha
    by_contra bad
    have f : 2 * LinearTag.count tag m < highOrder V m := by
      unfold highOrder Finsupp.sum LinearTag.count
      rw [mul_sum]
      apply Finset.sum_lt_sum
      · intro b hb
        split
        · simp
        next k => exact Nat.mul_le_mul_right _ (ord _ hb k)
      refine ⟨a,ha,?_⟩
      have ma := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
      split
      · rw [mul_zero]
        exact Nat.mul_pos (V.pos a) ma
      next k =>
        have p := ord a ha k
        exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne p (fun e => bad ⟨k,e.symm⟩)) ma
    omega
  contradiction

theorem mean_project (g : ∀ a, tag a ≠ none → V.p a = 1 → v a = 0 ∨ V.coeff a = 0)
    (i : Fin n) (m : α →₀ ℕ) :
    (if highOrder V m = 2 then LocalTag.series V (twice P s) j tag volume i v m else 0) =
      LocalTag.series V (twice P s) j tag volume i (quad V tag v) m := by
  by_cases a : ∀ z ∈ m.support, tag z ≠ none ∧ V.p z = 2
  · by_cases b : LinearTag.count tag m = 1
    · have o := quad_order V tag m a
      rw [b,mul_one] at o
      simp only [LocalTag.series,LinearTag.one,LinearTag.value,quad_weight,if_pos a,if_pos o]
    simp [LocalTag.series,LinearTag.one,b]
  have d : (if highOrder V m = 2 then LocalTag.series V (twice P s) j tag volume i v m
      else 0) = 0 := by
    split
    next u =>
      by_contra h
      exact a (mean_support V P j tag v s row g i m u h)
    rfl
  rw [d]
  simp only [LocalTag.series,LinearTag.one,LinearTag.value,quad_weight,if_neg a,zero_mul,ite_self]

#print axioms mean_project
end YMCS.Curvature.Jet
end
