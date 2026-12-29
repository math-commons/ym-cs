import LoopTimeDerivativeGram
/-!
# Reflection positivity and the finite energy Cauchy bound
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace UnitTime

variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma weight_form {F : (ι × κ) → (ι × κ) → ℂ} (h : LinkRP.formPositive F) (z : κ → ℂ) :
    LinkRP.formPositive (fun i j => ∑ a, ∑ b, z a * conj (z b) * F (i,a) (j,b)) := by
  intro c
  refine (h (fun v => c v.1 * z v.2)).trans_eq ?_
  simp only [Fintype.sum_prod_type,map_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

variable {β : ℝ} (l : ℕ) (C : ℕ → Spatial N) {w : Tape ℤ} {u : ℕ}

theorem gram_form (a : EvenBox N) (b : 1 ≤ β) {d : ℤ} (e : d = 0 ∨ d = 1)
    (t : ι → ℤ) (p : ∀ (j : ι) (i : Slots u), Front N (move (t j) (superposition w i))) :
    LinkRP.formPositive (fun i j => gram u (channel β l C w) (t i+t j+d)) := by
  let W := fun x : ι × Slots u => move (t x.1) (superposition w x.2)
  have h := weight_form (even_odd_form l C a b W (fun x => p x.1 x.2) e) coefficient
  have q (i j : ι) (r s : Slots u) :
      pair β l C (W (j,s)) (move d (W (i,r))) =
        pair β l C (superposition w s) (move (t i+t j+d) (superposition w r)) :=
    cross_eq l C (superposition w) r s _ _ _
  simp_rw [reflection_gram]
  simp_rw [q] at h
  exact h

theorem cauchy (a : EvenBox N) (b : 1 ≤ β)
    (p : ∀ i : Slots u, Front N (superposition w i))
    (q : ∀ i : Slots u, Front N (move 1 (superposition w i))) :
    ‖energy u (channel β l C w)‖^2 ≤
      (gram u (channel β l C w) 0).re * (gradientPair u (channel β l C w) 0).re := by
  let t : Fin 3 → ℤ := ![0,0,1]
  have h (j : Fin 3) (i : Slots u) : Front N (move (t j) (superposition w i)) := by
    fin_cases j
    · simpa [t] using p i
    · simpa [t] using p i
    · exact q i
  have z := LinkRP.schwarz (difference_form (gram_form l C a b (d:=0) (by simp) t h)) 1 0
  let K := gram u (channel β l C w)
  change ‖K 0 - K 1‖^2 ≤ (K 0 - K 1 - K 1 + K (1+1)).re * (K 0).re at z
  rw [energy,norm_mul,Complex.norm_natCast,mul_pow,gradientPair,
    ← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.re_ofReal_mul,zero_add]
  refine (mul_le_mul_of_nonneg_left z (sq_nonneg (u:ℝ))).trans_eq ?_
  simp only [K,Complex.add_re,Complex.sub_re]
  ring

end UnitTime

#print axioms UnitTime.weight_form
#print axioms UnitTime.gram_form
#print axioms UnitTime.cauchy

end YMCS.Torus.WilsonLoop.Time
