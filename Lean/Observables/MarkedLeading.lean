import MarkedRelabel

/-!
# Uniform extraction of the largest base from varying bounded amplitudes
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

lemma weaker (t : Tendsto P atTop atTop) (u : 0 < f) (v : f < g) :
    Tendsto (fun n => f^(P n)/g^(P n)) atTop (𝓝 0) := by
  have z := u.trans v
  have a := log_neg (div_pos u z) ((div_lt_one z).mpr v)
  have b := Real.tendsto_exp_atBot.comp (t.const_mul_atTop_of_neg a)
  refine b.congr fun n => ?_
  rw [← Real.div_rpow u.le z.le,Real.rpow_def_of_pos (div_pos u z)]
  rfl

lemma leading (t : Tendsto P atTop atTop) (p : ∀ x ∈ S, 0 < x)
    (h : S.Nonempty) (a : ∀ n, BoundedOn S C (D₀ n)) :
    Tendsto (fun n => series S (D₀ n) (P n) / S.max' h ^ (P n) - D₀ n (S.max' h))
      atTop (𝓝 0) := by
  let m := S.max' h
  have y : m ∈ S := S.max'_mem h
  have r (x : ℝ) (e : x ∈ S.erase m) :
      Tendsto (fun n => D₀ n x * (x^(P n) / m^(P n))) atTop (𝓝 0) := by
    have b := mem_of_mem_erase e
    have w : x < m := lt_of_le_of_ne (S.le_max' _ b) (ne_of_mem_erase e)
    have u := (weaker t (p x b) w).const_mul C
    rw [mul_zero] at u
    have g (n) : 0 ≤ x^(P n)/m^(P n) :=
      div_nonneg (rpow_nonneg (p x b).le _) (rpow_nonneg (p m y).le _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
      (.of_forall fun n => mul_nonneg (a n x b).1 (g n))
      (.of_forall fun n => mul_le_mul_of_nonneg_right (a n x b).2 (g n))
  have w := tendsto_finsetSum (S.erase m) r
  rw [Finset.sum_const_zero] at w
  refine w.congr fun n => ?_
  rw [sum_erase_eq_sub y,div_self (Real.rpow_pos_of_pos (p m y) _).ne',mul_one]
  simp only [← mul_div_assoc,← Finset.sum_div,series,m]

#print axioms weaker
#print axioms leading

end YMCS.Five.Exterior.Counts.Crossover
