import StripCutMixGate
/-! Conventions for complex coefficients and reversal of the signed level. No real-part projection is used for mixed entries. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Mixed
open scoped ComplexConjugate Classical
variable {k : ℤ} {D : Finset ℕ} {z₁ z₂ : ℕ → ℂ} {P Q : MatrixEntries} {Z : ℕ → ℕ → ℂ}

def orient (k : ℤ) : ℂ →+* ℂ :=
  if k < 0 then starRingEnd ℂ else RingHom.id ℂ

lemma orient_twice (k : ℤ) (c : ℂ) : orient k (orient k c) = c := by
  by_cases h : k < 0 <;> simp [orient,h]

lemma orient_conj (k : ℤ) (c : ℂ) : orient k (conj c) = conj (orient k c) := by
  by_cases h : k < 0 <;> simp [orient,h]

lemma orient_real (k : ℤ) (x : ℝ) : orient k (x : ℂ) = (x : ℂ) := by
  by_cases h : k < 0 <;> simp [orient,h]

lemma orient_norm (k : ℤ) (c : ℂ) : ‖orient k c‖ = ‖c‖ := by
  by_cases h : k < 0 <;> simp [orient,h]

def form (D : Finset ℕ) (z : ℕ → ℂ) (Z : ℕ → ℕ → ℂ) :=
  ∑ i ∈ D, ∑ j ∈ D, conj (z i) * z j * Z i j

def mix {E : Type} [AddCommMonoid E] [Module ℂ E]
    (D : Finset ℕ) (z : ℕ → ℂ) (P : ℕ → E) := ∑ i ∈ D, z i • P i

lemma form_orient (k : ℤ) (D : Finset ℕ) (z : ℕ → ℂ) (Z : ℕ → ℕ → ℂ) :
    form D z (fun i j => orient k (Z i j)) = orient k (form D (orient k ∘ z) Z) := by
  simp only [form,map_sum,map_mul,Function.comp_apply,orient_conj,orient_twice]

lemma form_div (D : Finset ℕ) (z : ℕ → ℂ) (Z : ℕ → ℕ → ℂ) (a : ℂ) :
    form D z (fun i j => Z i j / a) = form D z Z / a := by
  simp only [form,Finset.sum_div,mul_div_assoc]

lemma form_limit {Z : ℕ → ℕ → ℂ} {B : ℕ → ℕ → ℕ → ℂ} (D : Finset ℕ) (z : ℕ → ℂ)
    (h : ∀ i j, Tendsto (fun n => B n i j) atTop (𝓝 (Z i j))) :
    Tendsto (fun n => form D z (B n)) atTop (𝓝 (form D z Z)) :=
  tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (h i j).const_mul _

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
