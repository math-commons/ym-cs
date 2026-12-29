import CrossoverAspect

/-!
# Compact side ratios and an oscillating aspect ratio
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

lemma fraction (a : 0 < t) (p : x ∈ Set.Icc (2*t) (m*t)) (q : y ∈ Set.Icc (2*t) (n*t)) :
    (y:ℝ) / x ∈ Set.Icc (1/(m+1:ℝ)) (n+1:ℝ) := by
  have c : t ≤ x := by have := p.1; omega
  have d : t ≤ y := by have := q.1; omega
  have r : 0 < (x:ℝ) := by exact_mod_cast a.trans_le c
  constructor
  · rw [div_le_div_iff₀ (by positivity) r,one_mul,mul_comm (y:ℝ)]
    exact_mod_cast p.2.trans ((Nat.mul_le_mul_right _ (Nat.le_succ m)).trans
      (Nat.mul_le_mul_left _ d))
  rw [div_le_iff₀ r]
  exact_mod_cast q.2.trans ((Nat.mul_le_mul_right _ (Nat.le_succ n)).trans
    (Nat.mul_le_mul_left _ c))

theorem Scale.ratio (a : Scale (↑V) G L) (b : Scale (↑V) H L) (j : Axis) :
    ∃ z, Ratio (↑V) (count G j) (count H j) z := by
  obtain ⟨m,p⟩ := a.comparable
  obtain ⟨n,q⟩ := b.comparable
  have u : ∀ᶠ i in (V:Filter α),
      (count H j i:ℝ) / count G j i ∈ Set.Icc (1/(m+1:ℝ)) (n+1:ℝ) := by
    filter_upwards [p,q,a.live] with i x y e
    exact fraction e (x j) (y j)
  obtain ⟨z,h,t⟩ := (isCompact_Icc (a:=1/(m+1:ℝ)) (b:=(n+1:ℝ))).ultrafilter_le_nhds
    (V.map (fun i => (count H j i:ℝ) / count G j i)) (le_principal_iff.mpr u)
  exact ⟨z,lt_of_lt_of_le (by positivity) h.1,t⟩

def volumeAt (w : Mesh 1) : ℝ := number w 2 * (number w 0:ℝ) * number w 1

lemma ratio_volume (a : Ratio φ (count G 2) (count H 2) f)
    (b : Ratio φ (count G 0) (count H 0) g) (c : Ratio φ (count G 1) (count H 1) h) :
    Tendsto (fun i => volumeAt (H i) / volumeAt (G i)) φ (𝓝 (f*g*h)) := by
  simpa only [volumeAt,count,div_mul_div_comm] using (a.2.mul b.2).mul c.2

#print axioms fraction
#print axioms Scale.ratio
#print axioms ratio_volume

end YMCS.Five.Exterior.Counts.Crossover
