import FlowMotion
/-!
# A small purity derivative somewhere on the finite grid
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

theorem speed_bound (u : suitable (unitBox n m j 1) j) (v : suitable (unitBox n m j 2) j)
    (p : Prices 1 D) (h : x ∈ Set.Icc (1:ℝ) 2) (t : y ∈ Set.Icc (1:ℝ) 2)
    (a : ∀ x ∈ Set.Icc (1:ℝ) 2, |localScale k n m j x| < 1)
    (b : ∀ x ∈ Set.Icc (1:ℝ) 2, pureValue k n m j x ≤ C) :
    |speed k n m j y - speed k n m j x| ≤ C * (4 + bound k D) * size n m j ^ 2 * |y-x| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (𝕜:=ℝ) (1:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun _ z => (speed_deriv k n m j z).hasDerivWithinAt)
      (fun _ z => by rw [Real.norm_eq_abs]; exact acceleration_bound u v p z (a _ z) (b _ z)) h t

theorem slow (b : ∀ x ∈ Set.Icc (1:ℝ) 2, pureValue k n m j x ≤ C) :
    ∃ z ∈ Set.Icc (1:ℝ) 2, |speed k n m j z| ≤ C := by
  have a : (1:ℝ) ∈ Set.Icc (1:ℝ) 2 := by norm_num
  have d : (2:ℝ) ∈ Set.Icc (1:ℝ) 2 := by norm_num
  obtain ⟨z,r,_,v⟩ := chord (fun _ t => pure_deriv k n m j t) a d (by norm_num)
  refine ⟨z,r,abs_le.mpr ?_⟩
  constructor <;> linarith only [v,b _ a,b _ d,pure_pos k n m j 1,pure_pos k n m j 2]

theorem scan (u : suitable (unitBox n m j 1) j) (v : suitable (unitBox n m j 2) j)
    (p : Prices 1 D)
    (a : ∀ x ∈ Set.Icc (1:ℝ) 2, |localScale k n m j x| < 1)
    (b : ∀ x ∈ Set.Icc (1:ℝ) 2, pureValue k n m j x ≤ C) :
    ∃ i ≤ bins n m j, |speed k n m j (point (bins n m j) i)| ≤
      C + C * (4 + bound k D) * (1/((j:ℝ)+1)) := by
  obtain ⟨z,h,f⟩ := slow b
  obtain ⟨i,t,w⟩ := resolution h n m j
  refine ⟨i,t,?_⟩
  have hC := (pure_pos _ _ _ _ _).trans_le (b z h)
  have w₁ := speed_bound u v p h (point_mem (bins_pos _ _ _) t) a b
  rw [mul_assoc (C * _)] at w₁
  have w₂ := w₁.trans (mul_le_mul_of_nonneg_left w
    (mul_pos hC (add_pos (by norm_num) (bound_pos k D))).le)
  linarith only [f,w₂,abs_sub_abs_le_abs_sub (speed k n m j (point (bins n m j) i))
    (speed k n m j z)]

#print axioms speed_bound
#print axioms slow
#print axioms scan

end YMCS.Marked.FiniteLevel.Flow
