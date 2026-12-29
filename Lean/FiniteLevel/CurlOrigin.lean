import CurlAverage
/-!
# Accounting for the missing constant link exactly once
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

lemma origin_diag (q : k < N) (n : ℕ) : wave N k n * diag N 0 0 k =
    wave N k n * filterAt N k - if k = 0 then (1:ℝ) else 0 := by
  by_cases h : k = 0
  · subst k
    have z : wave N 0 n = 1 := by rw [wave_swap,wave_zero]
    simp [diag,filterAt,omega_zero,z]
  have e := omega_pos (Nat.pos_of_ne_zero h) q
  simp [diag,omega_zero,filterAt,div_self e.ne',h]

lemma origin_fiber (a : 2 ≤ n) (b : n+2 ≤ N) :
    fiber N n 0 0 = -(1/(N:ℝ)) := by
  unfold fiber
  rw [sum_congr rfl (fun _ h => origin_diag (mem_range.mp h) n),
    sum_sub_distrib,contact a b]
  simp [show 0 < N by omega,neg_div]

lemma fiber_formula (a : 2 ≤ n) (b : n+2 ≤ N) (z : (i,j) ∈ box N) :
    fiber N n i j = -sample N n (i,j) - if (i,j) = (0,0) then 1/(N:ℝ) else 0 := by
  obtain ⟨u,v⟩ := mem_product.mp z
  by_cases h : (i,j) = (0,0)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp [origin_fiber a b,sample,mode,lap]
  rw [if_neg h,sub_zero]
  apply fiber_eq a b
  by_cases t : i = 0
  · have r : j ≠ 0 := fun w => h (Prod.ext t w)
    exact add_pos_of_nonneg_of_pos (omega_nn _ _) (omega_pos (Nat.pos_of_ne_zero r) (mem_range.mp v))
  exact add_pos_of_pos_of_nonneg (omega_pos (Nat.pos_of_ne_zero t) (mem_range.mp u)) (omega_nn _ _)

def diagonal (N n : ℕ) :=
    (n:ℝ)^3 * ((∑ ij ∈ box N, fiber N n ij.1 ij.2)/(N:ℝ)^2)

theorem diagonal_eq (a : 2 ≤ n) (b : n+2 ≤ N) : diagonal N n = -magnitude N n := by
  have p : 0 < N := by omega
  have g : (0,0) ∈ box N := by simp [box,p]
  unfold diagonal magnitude
  rw [sum_congr rfl (fun ij h => fiber_formula a b (i:=ij.1) (j:=ij.2) h),
    sum_sub_distrib,sum_neg_distrib,sum_ite_eq' _ (0,0),if_pos g]
  field_simp
  ring

#print axioms origin_diag
#print axioms origin_fiber
#print axioms fiber_formula
#print axioms diagonal_eq

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
