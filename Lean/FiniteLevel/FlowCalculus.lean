import FlowUniform
/-!
# One-sided finite differences near either edge of a compact scale interval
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

variable {f g : ℝ → ℝ} {a b : ℝ}

lemma chord (d : ∀ t ∈ Set.Icc (1:ℝ) 2, HasDerivAt f (g t) t)
    (p : a ∈ Set.Icc (1:ℝ) 2) (q : b ∈ Set.Icc (1:ℝ) 2) (h : a < b) :
    ∃ z ∈ Set.Icc (1:ℝ) 2, z ∈ Set.Ioo a b ∧ g z * (b-a) = f b - f a := by
  have v := Set.Icc_subset_Icc p.1 q.2
  obtain ⟨z,r,e⟩ := exists_hasDerivAt_eq_slope f g h
    (fun t u => (d t (v u)).continuousAt.continuousWithinAt)
    (fun t u => d t (v (Set.Ioo_subset_Icc_self u)))
  exact ⟨z,v (Set.Ioo_subset_Icc_self r),r,(eq_div_iff (sub_pos.mpr h).ne').mp e⟩

theorem estimate (d : ∀ t ∈ Set.Icc (1:ℝ) 2, HasDerivAt f (g t) t)
    (e : ∀ x ∈ Set.Icc (1:ℝ) 2, ∀ y ∈ Set.Icc (1:ℝ) 2, |g y - g x| ≤ C * |y-x|)
    (w : 0 ≤ C) (p : x ∈ Set.Icc (1:ℝ) 2) (a : 0 < δ) (b : δ ≤ 1/2) :
    ∃ y ∈ Set.Icc (1:ℝ) 2, |y-x| = δ ∧
      |g x| * δ ≤ |f y - f x| + C * δ^2 := by
  have help (z : ℝ) (u : z ∈ Set.Icc (1:ℝ) 2) (v : |x-z| ≤ δ) :
      |g x| * δ ≤ |g z * δ| + C * δ^2 := by
    have t := (e z u x p).trans (mul_le_mul_of_nonneg_left v w)
    have s : |g x| ≤ |g z| + C*δ := by
      have k := abs_sub_le (g x) (g z) 0
      simp only [sub_zero] at k
      linarith only [k,t]
    rw [abs_mul,abs_of_pos a]
    exact (mul_le_mul_of_nonneg_right s a.le).trans_eq (by ring)
  rcases le_total x (3/2) with l|l
  · have q : x+δ ∈ Set.Icc (1:ℝ) 2 := ⟨by linarith [p.1],by linarith⟩
    obtain ⟨z,u,⟨h,i⟩,t⟩ := chord d p q (by linarith)
    rw [add_sub_cancel_left] at t
    refine ⟨_,q,by rw [add_sub_cancel_left,abs_of_pos a],?_⟩
    rw [← t]
    exact help z u (abs_le.mpr ⟨by linarith,by linarith⟩)
  have q : x-δ ∈ Set.Icc (1:ℝ) 2 := ⟨by linarith,by linarith [p.2]⟩
  obtain ⟨z,u,⟨h,i⟩,t⟩ := chord d q p (by linarith)
  rw [sub_sub_cancel] at t
  refine ⟨_,q,by rw [abs_sub_comm,sub_sub_cancel,abs_of_pos a],?_⟩
  rw [abs_sub_comm (f _),← t]
  exact help z u (abs_le.mpr ⟨by linarith,by linarith⟩)

#print axioms chord
#print axioms estimate

end YMCS.Marked.FiniteLevel.Flow
