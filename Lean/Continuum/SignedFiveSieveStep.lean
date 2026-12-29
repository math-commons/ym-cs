import SignedFivePositivePair
/-! Finite signed sieve with an absolute bound only at the final depth. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {ι : Type} {d : ℕ} {r' K : ℝ} {s : Finset ι} {φ : Finset ι → Finset ι → ℂ}

structure Truncated (φ : Finset ι → Finset ι → ℂ) (d : ℕ) (K r' : ℝ) : Prop where
  price : 0 ≤ K
  small : 0 ≤ r'
  split : ∀ A B : Finset ι, ∀ x, x ∉ A → x ∉ B →
    φ A (insert x B) = φ A B - φ (insert x A) B
  free : ∀ A : Finset ι, A.Nonempty → A.card ≤ d → ‖φ A ∅‖ ≤ K*r'^A.card
  last : ∀ A B : Finset ι, A.card = d → Disjoint A B → ‖φ A B‖ ≤ K*r'^d

def cheap (s : Finset ι) (r' : ℝ) := 2*s.card*r' ≤ 1

lemma cheap.fewer (e : cheap s r') (b : 0 ≤ r') {u : Finset ι} (h : u ⊆ s) :
    cheap u r' := by
  have a : (u.card:ℝ) ≤ s.card := by exact_mod_cast card_le_card h
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)) b).trans e

def allowance (K r' : ℝ) (A B : Finset ι) := (1+2*B.card*r') * (K*r'^A.card)

lemma allowance_ceiling (g : 0 ≤ K) (u : 0 ≤ r') (A : Finset ι) (e : cheap s r') :
    allowance K r' A s ≤ 2*(K*r'^A.card) :=
  mul_le_mul_of_nonneg_right (by unfold cheap at e; linarith) (by positivity)

lemma allowance_step (A B : Finset ι) {x : ι} (h : x ∉ A) (w : x ∉ B) :
    allowance K r' A B + 2*(K*r'^(insert x A).card) = allowance K r' A (insert x B) := by
  rw [allowance,allowance,card_insert_of_notMem h,card_insert_of_notMem w,pow_succ,Nat.cast_add,
    Nat.cast_one]
  ring

end YMCS.Marked.Shell.LocalPhase
end
