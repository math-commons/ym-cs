import TerminalInverse
import Mathlib.Tactic.FinCases
/-!
# The site-based three-dimensional symbol including momentum zero
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal

open Matrix
open scoped ComplexOrder

abbrev Vec := Fin 3 → ℂ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

def curl (g : Vec) : Mat :=
    !![0,-g 2,g 1; g 2,0,-g 0; -g 1,g 0,0]

def row (g : Vec) : Matrix Unit (Fin 3) ℂ := Matrix.of fun _ j => g j

variable (g v : Vec)

lemma curl_orthogonal : row g * curl g = 0 := by
  ext i j
  fin_cases j <;> simp [row,curl,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

lemma curl_range : g ⬝ᵥ curl g *ᵥ v = 0 := by
  exact congrFun (show row g *ᵥ curl g *ᵥ v = 0 by
    rw [mulVec_mulVec,curl_orthogonal,zero_mulVec]) ()

lemma curl_product (a : Vec) :
    curl g *ᵥ curl a *ᵥ v = (g ⬝ᵥ v) • a - (g ⬝ᵥ a) • v := by
  funext j
  fin_cases j <;> simp [curl,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

variable {g} {K B : Mat}

theorem curl_inject (h : ∀ w : Vec, star g ⬝ᵥ w = 0 → K *ᵥ w = 0 → w = 0)
    (p : g ≠ 0) (f : K = B * curl g) :
    ∀ v, row g *ᵥ v = 0 → B *ᵥ v = 0 → v = 0 := by
  intro v t b
  have t' : g ⬝ᵥ v = 0 := congrFun t ()
  have eq : curl g *ᵥ curl (star g) *ᵥ v = -((g ⬝ᵥ star g) • v) := by
    rw [curl_product, t', zero_smul, zero_sub]
  have y : curl (star g) *ᵥ v = 0 := by
    apply h _ (curl_range _ _)
    rw [f,← mulVec_mulVec,eq,mulVec_neg,mulVec_smul,b,smul_zero,neg_zero]
  rw [y,mulVec_zero,eq_comm,neg_eq_zero,smul_eq_zero] at eq
  exact eq.resolve_left (mt dotProduct_self_star_eq_zero.mp p)

theorem curl_recovery (p : g = 0 → Function.Injective B.mulVec)
    (h : g ≠ 0 → ∀ w : Vec, star g ⬝ᵥ w = 0 → K *ᵥ w = 0 → w = 0)
    (f : K = B * curl g) :
    IsUnit (gram B (row g)).det ∧ inverse B (row g) * K = curl g := by
  have i : ∀ v, row g *ᵥ v = 0 → B *ᵥ v = 0 → v = 0 := by
    by_cases e : g = 0
    · intro v _ b
      exact p e (by rw [b,mulVec_zero])
    exact curl_inject (h e) e f
  exact ⟨gram_unit _ _ i, inverse_force _ _ i (curl_orthogonal g) f⟩

#print axioms curl_product
#print axioms curl_inject
#print axioms curl_recovery

end YMCS.Terminal
