import StripSewn
set_option autoImplicit false
open Matrix Real Finset
open scoped ComplexOrder ComplexConjugate Classical
namespace YMCS.StripPrice
noncomputable section
namespace Cut
variable {I : Type} [Fintype I] [DecidableEq I]

def Mesh (R : ℕ) (s : ℝ) := 1 ≤ s ∧ ∃ n : ℕ, s*R=n

lemma even_mesh (R : ℕ) {m : ℕ} (h : 0 < m) : Mesh R (2*m) :=
  ⟨by have : (1:ℝ) ≤ m := by exact_mod_cast h
      linarith, 2*m*R,by push_cast; rfl⟩

structure Heat where
  J : Type
  fin : Fintype J
  dec : DecidableEq J
  T : Mat J
  positive : T.PosSemidef

attribute [instance] Heat.fin Heat.dec

/-- Lattice lengths are measured in units of R. There is no spectral
or insertion assumption. The same matrix must work for all lengths. -/
structure Boxes (R : ℕ) where
  width : 0 < R
  Z : ℝ → ℝ → ℝ → ℝ
  pos : ∀ s a b, Mesh R s → Mesh R a → Mesh R b → 0 < Z s a b
  swap : ∀ s a b, Mesh R s → Mesh R a → Mesh R b → Z s a b = Z a s b
  cycle : ∀ s a b, Mesh R s → Mesh R a → Mesh R b → Z s a b = Z b s a
  heat : ℝ → ℝ → Heat
  read : ∀ s a b, Mesh R s → Mesh R a → Mesh R b → ∀ n : ℕ, s*R=n →
    ((heat a b).T ^ n).trace = ↑(Z s a b)

namespace Boxes
variable {R : ℕ} (W : Boxes R)
def surplus := 2*log (W.Z 1 2 2) - log (W.Z 2 2 2)
def P (s a b : ℝ) := log (W.Z s a b)/(s*a*b)
lemma den {s a b : ℝ} (i : Mesh R s) (j : Mesh R a) (k : Mesh R b) :
    s*(a*b*W.P s a b) = log (W.Z s a b) := by
  have u : 0 < s := by linarith [i.1]
  have v : 0 < a := by linarith [j.1]
  have w : 0 < b := by linarith [k.1]
  unfold P
  field_simp
end Boxes

end Cut
end
end YMCS.StripPrice
