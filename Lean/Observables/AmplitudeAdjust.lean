import AmplitudeScale

/-!
# Rounding a change of scale at any positive real ratio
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

def inset (z : ℝ) (n : ℕ) := ⌈min 1 z * n⌉₊
def dial (z : ℝ) (n : ℕ) := ⌈z*n⌉₊+2

lemma inset_le (z : ℝ) (n : ℕ) : inset z n ≤ n :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) (min_le_left _ _))

lemma inset_lo (p : 0 < z) (a : 2*n ≤ t) : 2*inset z n ≤ dial z t := by
  have b : 0 ≤ min 1 z * n := by positivity
  have i := Nat.ceil_lt_add_one b
  have u : 2*(n:ℝ) ≤ t := by exact_mod_cast a
  have c := mul_le_mul_of_nonneg_left u p.le
  have d := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) z) (Nat.cast_nonneg (α:=ℝ) n)
  suffices 2*(inset z n:ℝ) ≤ (dial z t:ℝ) by exact_mod_cast this
  unfold dial inset
  push_cast
  linarith only [c,d,i,Nat.le_ceil (z*t)]

lemma dial_hi (p : 0 < z) :
    ∃ K : ℕ, ∀ t : ℕ, 0 < t → dial z t ≤ K*t := by
  obtain ⟨K,g⟩ := exists_nat_gt (z+3)
  refine ⟨K,fun t a => ?_⟩
  have e : 1 ≤ (t:ℝ) := by exact_mod_cast a
  suffices (dial z t:ℝ) ≤ K*(t:ℝ) by exact_mod_cast this
  unfold dial
  push_cast
  linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ z*t),
    mul_le_mul_of_nonneg_right g.le (Nat.cast_nonneg (α:=ℝ) t),e]

lemma Scale.inset (a : Scale φ G L) (p : 0 < z) :
    Scale φ G (fun i => inset z (L i)) := by
  have e : 0 < min 1 z := lt_min one_pos p
  obtain ⟨K,c⟩ := a.comparable
  obtain ⟨J,g⟩ := exists_nat_gt (K / min 1 z)
  refine ⟨a.spacing,tendsto_atTop_mono ?_ (a.diverge.const_mul_atTop e),J,?_⟩
  · intro i
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (G i).pos.le
  filter_upwards [c] with i b j
  refine ⟨(Nat.mul_le_mul_left 2 (inset_le _ _)).trans (b j).1,(b j).2.trans ?_⟩
  have y := mul_le_mul_of_nonneg_right ((div_lt_iff₀ e).mp g).le (Nat.cast_nonneg (α:=ℝ) (L i))
  rw [mul_assoc] at y
  exact_mod_cast y.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg J))

#print axioms inset_le
#print axioms inset_lo
#print axioms dial_hi
#print axioms Scale.inset

end YMCS.Five.Exterior.Counts.Crossover
