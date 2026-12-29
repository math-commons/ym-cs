import ThresholdCell

/-!
# Recovery of all power sums by descending through the Newton recursion
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal
namespace YMCS.Five.Exterior.Counts.Crossover
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Stress (bareList bare_valid)
open Corner.Clover (Window Domain aspect bulkWeight)
open Corner.Dominance (Frame)
open PrimeTrace (heat)
variable {β M σ : ℝ} {k : ℤ} {l d : ℕ}
variable {n m j i a b c s t x y u v J K : ℕ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G : α → Mesh 1}
variable {L U T X Y : α → ℕ} {A B : Fin d → ℝ≥0}

open InfiniteBox.Discrete (number)
open Corner.Dominance (stretch_eq)

open Corner

variable {ρ : ℝ}

variable {T' X' Y' : α → ℕ} {f g h z : ℝ}
open PrimeTrace (elements detect read_elements heat_zero)

variable {H : α → Mesh 1} {j₀ : Axis}

variable {D : α → Mesh 1}


open Dominance (Approximates reads paid sampleSum Squared)
open Torus.Bridge Torus.Rigid
open Stress (unitWeight)
variable {r : α → ℕ} {W : α → Torus.Bridge.Chart.Input → ℂ} {C : ℝ}
variable {b₀ : Fin d → ℝ} {c₀ : α → Fin d → ℝ}

variable {S : Finset ℝ} {c b : ℝ → ℝ}

variable {I J : Type} {P : ℕ → ℝ} {D₀ : ℕ → ℝ → ℝ}
variable {κ : I → ℝ} {τ : J → ℝ} {Λ : I → ℝ → ℝ} {Γ : J → ℝ → ℝ}

variable {K₁ : Type} {υ : K₁ → ℝ}
variable {P₁ : J → K₁ → ℝ → ℝ} {P₂ : K₁ → I → ℝ → ℝ} {P₃ : I → J → ℝ → ℝ}
variable {R : I → J → K₁ → α → ℝ}

variable {Q : ℕ → ℝ}

lemma newton_descend (n j : ℕ) (p : 0 < j)
    (e : ∀ i, 0 < i → i < n+j → P i = Q i)
    (v : newton P n j = newton Q n j) : P (n+j) = Q (n+j) := by
  induction n generalizing j with
  | zero => simpa [newton] using v
  | succ n ih =>
    rw [newton,newton,e j p (by omega),
      power_agree n 1 one_pos (fun i r t => e i r (by omega))] at v
    rw [show n+1+j = n+(j+1) by omega]
    exact ih _ (by omega) (fun i r t => e i r (by omega)) (by linarith only [v])

lemma recover_powers (a : ∀ j, coefficient P j = coefficient Q j)
    (n : ℕ) (p : 0 < n) : P n = Q n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ t =>
      have b := a (t+1)
      rw [coefficient,coefficient] at b
      exact newton_descend t 1 one_pos (fun j u v => ih j v u)
        ((div_left_inj' (by positivity : (t:ℝ)+1 ≠ 0)).mp b)

theorem recover_finite (I : Finset ℕ) (w v : ℕ → ℝ)
    (e : ∀ j, 0 < j → j ≤ I.card → power w I j = power v I j)
    (n : ℕ) (p : 0 < n) : power w I n = power v I n := by
  refine recover_powers (fun j => ?_) n p
  rcases le_or_gt j I.card with u|u
  · exact coefficient_agree j fun i a b => e i a (b.trans u)
  rw [finite_newton,finite_newton,elem_short _ _ u,elem_short _ _ u]

def omitFirst (A : Fin d → ℝ≥0) (j : ℕ) : ℝ :=
  if e : j < d then (A ⟨j,e⟩:ℝ) else 0

lemma first_added (a : ListBound A) (u : 0 < d) (n : ℕ) :
    1 + power (omitFirst A) ((range d).erase 0) n = heat A n := by
  have g : heat A n = power (omitFirst A) (range d) n := by
    rw [heat,power,Finset.sum_range]
    exact sum_congr rfl fun i _ => by simp [omitFirst]
  rw [g,power,power,← add_sum_erase _ _ (mem_range.mpr u)]
  simp only [omitFirst,dif_pos u,a.2 ⟨0,u⟩ rfl,NNReal.coe_one,one_pow]

theorem finite_curve (a : ListBound A) (b : ListBound B) (u : 0 < d)
    (e : ∀ m : ℕ, 0 < m → m < d → curve A m = curve B m) : curve A = curve B := by
  apply curve_unique
  intro n p
  rw [← first_added a u,← first_added b u]
  refine congrArg (fun y => 1 + y) (recover_finite _ _ _ ?_ n p)
  intro j r v
  rw [card_erase_of_mem (mem_range.mpr u),card_range] at v
  have z := e j r (by omega)
  rw [curve_heat,curve_heat,← first_added a u,← first_added b u] at z
  exact add_left_cancel z

#print axioms newton_descend
#print axioms recover_powers
#print axioms recover_finite
#print axioms first_added
#print axioms finite_curve

end YMCS.Five.Exterior.Counts.Crossover
