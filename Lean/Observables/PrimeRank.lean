import PrimeReduction

/-!
# Exterior vanishing for a row of finite real transfer values
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Five.Exterior.PrimeTrace
variable {R S : Type} [CommRing R] [CommRing S] {P Q : ℕ → R}
variable {m n j p k d r s : ℕ}

open scoped NNReal
variable {M N : MonoidAlgebra ℤ ℝ≥0} {a : ℕ → ℕ}
variable {A B : ℕ → Fin d → ℝ≥0} {u v : Fin d → ℝ≥0}

lemma real_mark (P : ℕ → ℝ) (j n : ℕ) :
    mark P j n = (n.factorial:ℝ) * newton P n j := by
  induction n generalizing j with
  | zero => simp [mark,newton]
  | succ n ih =>
    rw [mark,newton,ih,ih,Nat.factorial_succ]
    push_cast
    field_simp

lemma real_exterior (P : ℕ → ℝ) (n : ℕ) :
    exterior P n = (n.factorial:ℝ) * coefficient P n := by
  cases n with
  | zero => simp [exterior,coefficient]
  | succ n =>
    rw [exterior_succ,real_mark,coefficient,Nat.factorial_succ]
    push_cast
    field_simp

lemma heat_vanish (u : Fin d → ℝ≥0) (b : d < n) : exterior (heat u) n = 0 := by
  let w : ℕ → ℝ := fun i => if h : i < d then (u ⟨i,h⟩:ℝ) else 0
  have g : heat u = power w (range d) := by
    funext j
    rw [heat,power,Finset.sum_range]
    exact sum_congr rfl fun i _ => by simp [w]
  rw [real_exterior,g,finite_newton,elem_short _ _ (by rwa [card_range]),mul_zero]

def Paired (A B : ℕ → Fin d → ℝ≥0) := ∀ n j, heat (A n) j = heat (B j) n

lemma Paired.vanish (e : Paired A B) (b : d < p) :
    exterior (fun n => elements ℤ (A n)) p = 0 := by
  have w (j) : read j (exterior (fun n => elements ℤ (A n)) p) = 0 := by
    rw [exterior_map]
    simp only [read_elements,e _ _]
    exact heat_vanish (B j) b
  exact detect (a:=id) tendsto_id (w 0) w

#print axioms real_mark
#print axioms real_exterior
#print axioms heat_vanish
#print axioms Paired.vanish

end YMCS.Five.Exterior.PrimeTrace
