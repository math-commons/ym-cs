import CrossoverNodes

/-!
# The whole bulk-normalized line has the same limiting finite power sum representation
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

lemma retained_eq (l d n t x y : ℕ) (w : Mesh 1) :
    retained (beta 1 w.a) l d (n*t) x y = ∑ j : Fin d, level l w t x y j ^ n := by
  rw [retained,Finset.sum_range]
  simp only [level,weights,← pow_mul,Nat.mul_comm t n]

lemma agreement (w : Mesh 1) (l d s x y : ℕ) (p : 0 ≤ beta 1 w.a) (g : 2 ≤ s) :
    sheet l w s x y =
      exp (adjust l w s x y) *
        (retained (beta 1 w.a) l d s x y + discarded (beta 1 w.a) l d s x y) := by
  rw [sheet,adjust,split_heat p g,← exp_add,sub_add_cancel]

theorem Tracks.line (g : Tracks φ G l T X Y A)
    (w : Clover.Window φ G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (t : Fits φ L U T) (b : Fits φ L U X) (c : Fits φ L U Y)
    (a : 0 < n) :
    Tendsto (fun i => sheet l (G i) (n*T i) (X i) (Y i)) φ (𝓝 (heat A n)) := by
  obtain ⟨v,z⟩ := vanish w p (t.scale a) b c
  have u := tendsto_finsetSum univ fun j _ => (g j).pow n
  have y := ((Real.continuous_exp.tendsto _).comp v).mul (u.add z)
  rw [exp_zero,one_mul,add_zero] at y
  refine y.congr' ?_
  filter_upwards [valid_late w p (t.scale a)] with i e
  rw [agreement _ _ d _ _ _ e.1 e.2,retained_eq]
  rfl

lemma cyclic (l : ℕ) (w : Mesh 1) (a b c : ℕ) :
    sheet l w a b c = sheet l w b c a := by rw [sheet,sheet,excess_rotate]

#print axioms retained_eq
#print axioms agreement
#print axioms Tracks.line
#print axioms cyclic

end YMCS.Five.Exterior.Counts.Crossover
