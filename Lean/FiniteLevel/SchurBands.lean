import SchurContraction
/-!
# Folding and counting a periodic frequency coordinate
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

def radius (i : Fin N) : ℕ := min i.val (N-i.val)

lemma at_zero (i : Fin N) : radius i = 0 ↔ i.val = 0 := by
  unfold radius
  omega

lemma folded (i : Fin N) : omega N (radius i) = omega N i := by
  have n : 0 < N := i.pos
  unfold radius
  rcases le_total i.val (N-i.val) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  have e := congrArg Complex.re (phase_reverse n i.isLt.le)
  rw [Complex.conj_re,phase_re,phase_re] at e
  linarith

lemma rising (i : Fin N) :
    16 * (radius i:ℝ)^2 ≤ (N:ℝ)^2 * omega N i := by
  have n : 0 < (N:ℝ) := by exact_mod_cast i.pos
  have p : 2*radius i ≤ N := by unfold radius; omega
  have b := lap_ge (p:=(radius i:ℝ)/N) (by positivity)
    (by rw [div_le_div_iff₀ n (by norm_num)]; nlinarith [show (2:ℝ)*radius i ≤ N by exact_mod_cast p])
  rw [div_pow,← mul_div_assoc] at b
  rw [← folded i,omega,mul_comm ((N:ℝ)^2)]
  exact (div_le_iff₀ (by positivity : 0 < (N:ℝ)^2)).mp b

def slice (N r : ℕ) : Finset (Fin N) := univ.filter fun i => radius i ≤ r

lemma slice_count (N r : ℕ) : (slice N r).card ≤ (r+1)*2 := by
  let f : Fin N → ℕ × Bool := fun i => (radius i, decide (i.val ≤ N-i.val))
  have h : Set.InjOn f (↑(slice N r)) := by
    intro i _ j _ e
    have g := congrArg Prod.fst e
    have d := congrArg Prod.snd e
    simp only [f,decide_eq_decide,radius] at g d
    ext
    omega
  have s : ∀ i ∈ slice N r, f i ∈ (range (r+1)) ×ˢ (univ : Finset Bool) := by
    intro i t
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp t).2),mem_univ _⟩
  simpa using card_le_card_of_injOn f s h

lemma slice_bound (i : Fin N) (p : 0 < radius i) :
    ((slice N (radius i)).card:ℝ)^2 ≤ (N:ℝ)^2 * omega N i := by
  have a : (slice N (radius i)).card ≤ 4*radius i := by
    have := slice_count N (radius i)
    omega
  have b : ((slice N (radius i)).card:ℝ) ≤ 4*(radius i:ℝ) := by exact_mod_cast a
  refine le_trans ?_ (rising i)
  nlinarith [pow_le_pow_left₀ (by positivity) b 2]

end Shell

#print axioms Shell.at_zero
#print axioms Shell.folded
#print axioms Shell.rising
#print axioms Shell.slice_count
#print axioms Shell.slice_bound

end YMCS.Curvature.Block
