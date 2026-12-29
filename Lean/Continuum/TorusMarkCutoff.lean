import TorusMarkPrice
/-! Absorb all polynomial losses, with the possible phase loss kept in the threshold. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Torus.Vacuum.Forest
variable {s c α P : ℝ} {m : ℕ}
variable {I : Type*} {F : Filter I} {r : I → Mesh 1} {L : Period}
open Real
variable {A B : ℝ}

def cutoff (α A : ℝ) (n : ℕ) (B β : ℝ) :=
  (A + ((4*n+16:ℕ):ℝ)*log β + log B) / (α*β)

lemma cutoff_nonneg (p : 0 < α) (q : 0 ≤ A) (n : ℕ) (u : 1 ≤ B) (b : 1 ≤ β) :
    0 ≤ cutoff α A n B β := by
  have v := log_nonneg u
  have w := log_nonneg b
  unfold cutoff
  positivity

lemma cutoff_price (p : 0 < α) (A : ℝ) (n : ℕ) (u : 0 < B) (b : 0 < β) :
    β^(4*n) * β^4 * price A α (cutoff α A n B β) β * B = β⁻¹ := by
  have e : α * cutoff α A n B β * β = A + ((4*n+16:ℕ):ℝ) * log β + log B := by
    unfold cutoff
    field_simp
  rw [price,e,exp_neg,exp_add,exp_add,exp_log u,Real.exp_nat_mul,exp_log b,
      pow_add]
  have z := exp_pos A
  field_simp

end YMCS.Marked.Stencil
end
