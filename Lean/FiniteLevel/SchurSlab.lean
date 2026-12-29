import SchurBands
/-!
# Covering the reciprocal Laplacian by three summable families of frequency slices
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
variable {N : ℕ}

namespace Shell

def cover (i j k : Fin N) : ℝ :=
  if j ∈ slice N (radius i) then
    if k ∈ slice N (radius i) then (omega N i)⁻¹ else 0
  else 0

lemma cover_nonneg (i j k : Fin N) : 0 ≤ cover i j k := by
  unfold cover
  split_ifs
  · exact inv_nonneg.mpr (omega_nn _ _)
  all_goals exact le_rfl

lemma by_slice (i : Fin N) : (∑ j, ∑ k, cover i j k) ≤ (N:ℝ)^2 := by
  let s := slice N (radius i)
  have e : (∑ j, ∑ k, cover i j k) = (s.card:ℝ)^2 / omega N i := by
    simp only [cover,← ite_sum_zero,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul,s]
    ring
  rw [e]
  by_cases a : radius i = 0
  · rw [(at_zero i).mp a,omega_zero,div_zero]
    exact sq_nonneg _
  have b := Nat.pos_of_ne_zero a
  have v := omega_pos (Nat.pos_of_ne_zero fun h => a ((at_zero i).mpr h)) i.isLt
  exact (div_le_iff₀ v).mpr (slice_bound i b)

lemma by_axis (N : ℕ) :
    (∑ i : Fin N, ∑ j, ∑ k, cover i j k) ≤ (N:ℝ)^3 := by
  refine (sum_le_sum fun i _ => by_slice i).trans_eq ?_
  simp
  ring

lemma top (i j k : Fin N) (a : radius j ≤ radius i) (b : radius k ≤ radius i) :
    (denom N i j k)⁻¹ ≤ cover i j k := by
  have s : j ∈ slice N (radius i) := mem_filter.mpr ⟨mem_univ _,a⟩
  have t : k ∈ slice N (radius i) := mem_filter.mpr ⟨mem_univ _,b⟩
  rw [cover, if_pos s, if_pos t]
  by_cases p : radius i = 0
  · have y := (at_zero j).mp (by omega)
    have z := (at_zero k).mp (by omega)
    simp [denom,y,z,omega_zero]
  have v := omega_pos (Nat.pos_of_ne_zero fun h => p ((at_zero i).mpr h)) i.isLt
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le v (show omega N i ≤ denom N i j k from
    (le_add_of_nonneg_right (omega_nn N j)).trans (le_add_of_nonneg_right (omega_nn N k)))

end Shell

#print axioms Shell.cover_nonneg
#print axioms Shell.by_slice
#print axioms Shell.by_axis
#print axioms Shell.top

end YMCS.Curvature.Block
