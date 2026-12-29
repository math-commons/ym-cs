import CrossoverReal

/-!
# Changing one length by a convergent ratio and rotating the transfer direction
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

def Ratio (φ : Filter α) (T T' : α → ℕ) (z : ℝ) :=
  0 < z ∧ Tendsto (fun i => (T' i:ℝ) / T i) φ (𝓝 z)

lemma change_level (w : Mesh 1) (p : 0 ≤ beta 1 w.a) (a : 2 ≤ t) (l s x y j : ℕ) :
    level l w t x y j ^ ((s:ℝ)/t) = level l w s x y j := by
  have v := bare_valid (l:ℤ) x y p
  have d : 0 ≤ Stress.unitWeight (bareList l (beta 1 w.a) x y) j :=
    div_nonneg (v.1 _) v.top.le
  have u : (t:ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  rw [level,level,weights,weights,← Real.rpow_natCast_mul d,mul_div_cancel₀ _ u,rpow_natCast]

lemma Tracks.change (b : Tracks φ G l T X Y A)
    (w : Clover.Window φ G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (t : Fits φ L U T) (u : Ratio φ T T' f) :
    Tracks φ G l T' X Y (powerList A f) := by
  intro j
  refine ((b j).rpow u.2 (Or.inr u.1)).congr' ?_
  filter_upwards [valid_late w p t] with i a
  exact change_level _ a.1 a.2 ..

theorem Tracks.step (b : Tracks (↑V) G l T X Y A)
    (w : Clover.Window (↑V) G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (t : Fits (↑V) L U T) (x : Fits (↑V) L U X) (y : Fits (↑V) L U Y)
    (t' : Fits (↑V) L U T') (u : Ratio (↑V) T T' f) :
    ∃ B : Fin d → ℝ≥0, Tracks (↑V) G l X Y T' B ∧ ∀ z, curve B z = curve A (f*z) := by
  obtain ⟨B,_,r⟩ := extract w p x Y T'
  have e := curve_unique ((b.change w p t u).turn w p t' x y r)
  exact ⟨B,r,fun z => by rw [← e,curve_scale]⟩

#print axioms change_level
#print axioms Tracks.change
#print axioms Tracks.step

end YMCS.Five.Exterior.Counts.Crossover
