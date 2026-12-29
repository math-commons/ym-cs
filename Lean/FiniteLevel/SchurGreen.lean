import SchurSlab
/-!
# A volume-independent diagonal Green bound on every three-dimensional cube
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

lemma point (i j k : Fin N) :
    (denom N i j k)⁻¹ ≤ cover i j k + cover j i k + cover k j i := by
  rcases le_total (radius j) (radius i) with ji|ij
  · rcases le_total (radius k) (radius i) with ki|ik
    · linarith only [top i j k ji ki,cover_nonneg j i k,cover_nonneg k j i]
    have e : denom N i j k = denom N k j i := by unfold denom; ring
    rw [e]
    linarith only [top k j i (ji.trans ik) ik,cover_nonneg j i k,cover_nonneg i j k]
  rcases le_total (radius k) (radius j) with kj|jk
  · have e : denom N i j k = denom N j i k := by unfold denom; ring
    rw [e]
    linarith only [top j i k ij kj,cover_nonneg i j k,cover_nonneg k j i]
  have e : denom N i j k = denom N k j i := by unfold denom; ring
  rw [e]
  linarith only [top k j i jk (ij.trans jk),cover_nonneg j i k,cover_nonneg i j k]

lemma volume (N : ℕ) :
    (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (denom N i j k)⁻¹) ≤ 3*(N:ℝ)^3 := by
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
    point i j k).trans ?_
  simp only [sum_add_distrib]
  have a : (∑ i : Fin N, ∑ j, ∑ k, cover j i k) ≤ (N:ℝ)^3 := by
    rw [sum_comm]
    exact by_axis N
  have b : (∑ i : Fin N, ∑ j, ∑ k, cover k j i) ≤ (N:ℝ)^3 := by
    rw [sum_comm]
    simp_rw [sum_comm (s:=univ) (t:=univ) (f:=fun i k : Fin N => cover k _ i)]
    rw [sum_comm]
    exact by_axis N
  linarith only [a,b,by_axis N]

lemma green_sum_at_zero (L : ℕ+) :
    propagator (0:Point L) =
      ((∑ i : Fin L, ∑ j : Fin L, ∑ k : Fin L, (denom L i j k)⁻¹)/(L:ℝ)^3:ℝ) := by
  simp only [propagator, Grid, Fintype.sum_prod_type,greenTerm, AddChar.map_zero_eq_one,
    stiffness,one_div,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_inv]

theorem scalar_bound (L : ℕ+) : scalar (0:Point L) ≤ 3 := by
  rw [scalar,green_sum_at_zero,Complex.ofReal_re]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < (L:ℝ)^3)).mpr (volume L)

end Shell

#print axioms Shell.point
#print axioms Shell.volume
#print axioms Shell.green_sum_at_zero
#print axioms Shell.scalar_bound

end YMCS.Curvature.Block
