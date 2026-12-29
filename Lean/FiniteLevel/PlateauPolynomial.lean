import PlateauLarge
/-!
# A polynomial comparison of five partition functions with no logarithms
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
open FiveBox FiveBox.CapSignal
variable {l : ℕ} {P : Period → ℝ} {A : Schedule}
variable {a b c : ℕ}

def price (D : Logs) (r a b c : ℕ) :=
  D (a,b,c)^8 * (r:ℝ)^(a*b*c) ≤ (r + allowanceAt r)^8 * D (2,2,2)^(a*b*c)

def Compare (D : Logs) (r : ℕ) :=
  price D r 1 1 1 ∧ price D r 1 1 3 ∧ price D r 1 3 3 ∧ price D r 3 3 3

variable {D : Logs}

lemma power_id (h : 0 < D (a,b,c)) (i : 0 < D (2,2,2)) (o : 0 < r) :
    reading (log ∘ D) r a b c ^ 8 * D (2,2,2)^(a*b*c) =
      D (a,b,c)^8 * (r:ℝ)^(a*b*c) := by
  have e : reading (log ∘ D) r a b c ^ 8 =
      exp ((8:ℕ)*log (D (a,b,c)) + (a*b*c:ℕ)*log r - (a*b*c:ℕ)*log (D (2,2,2))) := by
    rw [reading,← exp_nat_mul]
    dsimp only [Function.comp_apply]
    congr 1
    push_cast
    ring
  rw [e,exp_sub,exp_add,exp_nat_mul,exp_nat_mul,exp_nat_mul,exp_log h,exp_log i,
    exp_log (by positivity),div_mul_cancel₀ _ (by positivity)]

lemma price_iff (h : 0 < D (a,b,c)) (i : 0 < D (2,2,2)) (o : 0 < r) :
    price D r a b c ↔ reading (log ∘ D) r a b c ≤ r + allowanceAt r := by
  have e := allowance_pos r
  rw [price,← power_id h i o,mul_le_mul_iff_left₀ (by positivity)]
  exact pow_le_pow_iff_left₀ (exp_pos _).le (by positivity) (by decide)

theorem compare_iff {W : ℕ → Logs} (p : ∀ s, ∀ᶠ j in atTop, 0 < W j s) (o : 0 < r) :
    ∀ᶠ j in atTop, Compare (W j) r ↔ Verdict (log ∘ W j) r := by
  filter_upwards [p (1,1,1),p (1,1,3),p (1,3,3),p (3,3,3),p (2,2,2)] with _ a b c d i
  rw [Compare,Verdict,price_iff a i o,price_iff b i o,price_iff c i o,price_iff d i o]

#print axioms power_id
#print axioms price_iff
#print axioms compare_iff
end YMCS.Marked.FiniteLevel.Plateau
