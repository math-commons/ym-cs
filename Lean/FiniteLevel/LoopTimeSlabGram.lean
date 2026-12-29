import LoopTimeSingleLink
/-!
# Reflected matrix elements of finite slab superpositions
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

def offset {u : ℕ} (i : Fin u × Bool) : ℤ :=
  (i.1.val:ℤ) + if i.2 then u else 0

def coefficient {u : ℕ} (i : Fin u × Bool) : ℂ :=
  if i.2 then -(u:ℂ)⁻¹ else (u:ℂ)⁻¹

def superposition (w : Tape ℤ) {u : ℕ} (i : Fin u × Bool) := move (offset i) w

lemma mean_fin (u : ℕ) (g : ℤ → ℂ) :
    mean u g = (u:ℂ)⁻¹ * ∑ r : Fin u, g r.val := by
  rw [mean,Fin.sum_univ_eq_sum_range (fun i => g i)]

theorem expansion (u : ℕ) (g : ℤ → ℂ) (d : ℤ) :
    gram u g d = ∑ i : Fin u × Bool, ∑ j : Fin u × Bool,
      coefficient i * conj (coefficient j) * g (offset j + (offset i + d)) := by
  simp only [Fintype.sum_prod_type]
  rw [gram,mean_fin,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s:=(univ : Finset Bool)),mean_fin,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_bool,coefficient,offset,ite_true,Bool.false_eq_true,ite_false,
    map_neg,map_inv₀,Complex.conj_natCast,bend,jump]
  ring_nf

def channel (β : ℝ) (l : ℕ) (C : ℕ → Spatial N) (w : Tape ℤ) (d : ℤ) :=
  pair β l C w (move d w)

variable (β : ℝ) (l : ℕ) (C : ℕ → Spatial N) (w : Tape ℤ) (u : ℕ)

theorem reflection_gram (d : ℤ) :
    gram u (channel β l C w) d = ∑ i : Fin u × Bool, ∑ j : Fin u × Bool,
      coefficient i * conj (coefficient j) *
        pair β l C (superposition w j) (move d (superposition w i)) := by
  rw [expansion]
  simp only [channel,superposition,move_move,pair_move]

theorem reflection_norm (a : EvenBox N) (b : 1 ≤ β)
    (h : ∀ i : Fin u × Bool, Front N (superposition w i)) :
    0 ≤ gram u (channel β l C w) 0 := by
  rw [reflection_gram]
  simp only [move_zero]
  exact site_form l C a b _ h coefficient

theorem reflection_energy :
    energy u (channel β l C w) = (u:ℂ) * ∑ i : Fin u × Bool, ∑ j : Fin u × Bool,
      coefficient i * conj (coefficient j) *
        (pair β l C (superposition w j) (superposition w i) -
         pair β l C (superposition w j) (move 1 (superposition w i))) := by
  rw [energy,reflection_gram,reflection_gram]
  simp only [move_zero,mul_sub,sum_sub_distrib]

end UnitTime

#print axioms UnitTime.mean_fin
#print axioms UnitTime.expansion
#print axioms UnitTime.reflection_gram
#print axioms UnitTime.reflection_norm
#print axioms UnitTime.reflection_energy

end YMCS.Torus.WilsonLoop.Time
