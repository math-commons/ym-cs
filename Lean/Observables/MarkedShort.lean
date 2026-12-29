import MarkedRoom

/-!
# A negligible anchor leaves the same real powers of every surviving eigenvalue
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
variable {r : α → ℕ} {W : α → Input → ℂ} {C : ℝ}
variable {b₀ : Fin d → ℝ} {c₀ : α → Fin d → ℝ}

def spectrum (l : ℕ) (w : Mesh 1) (x y : ℕ) :=
  unitWeight (bareList l (beta 1 w.a) x y)

def weighted (A : Fin d → ℝ≥0) (b : Fin d → ℝ) (z : ℝ) :=
  ∑ j, b j * (A j:ℝ)^z

lemma Tracks.power (g : Tracks φ G l T X Y A)
    (w : Clover.Window φ G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (b : Fits φ L U T) (v : Ratio φ T T' z) (j : Fin d) :
    Tendsto (fun i => spectrum l (G i) (X i) (Y i) j ^ T' i) φ (𝓝 ((A j:ℝ)^z)) :=
  g.change w p b v j

lemma Tracks.weighted (g : Tracks φ G l T X Y A)
    (w : Clover.Window φ G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (t : Space φ L U T) (b : Space φ L U T') (v : Ratio φ T T' z)
    (y : ∀ j, Tendsto (fun i => c₀ i j) φ (𝓝 (b₀ j))) :
    Tendsto (fun i => sampleSum (c₀ i) (spectrum l (G i) (X i) (Y i)) (rest L T' i))
      φ (𝓝 (weighted A b₀ z)) :=
  tendsto_finsetSum univ fun j _ => (y j).mul (g.power w p t.1 (t.rest_ratio b.1 v) j)

lemma tail_power (w : Clover.Window φ G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (b : Space φ L U T) (x : Fits φ L U X) (y : Fits φ L U Y) :
    Tendsto (fun i => spectrum l (G i) (X i) (Y i) d ^ rest L T i) φ (𝓝 0) := by
  obtain ⟨_,v,_⟩ := p.adequate.exists
  have u := tendsto_exp_neg_atTop_nhds_zero.comp (w.lower.const_mul_atTop p.rate)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
  · filter_upwards [v.begins w.mesh] with i a
    have e := bare_valid (l:ℤ) (X i) (Y i) a.nn
    exact pow_nonneg (div_nonneg (e.1 _) e.top.le) _
  filter_upwards [w.fits v.pos,v.begins w.mesh,x.above,y.above,b.late (floor_positive w)]
    with i f a h j z
  have e := bare_valid (l:ℤ) (X i) (Y i) a.nn
  have g := a.gap (show _ ≤ X i by omega) (show _ ≤ Y i by omega) (le_refl d)
  refine (pow_le_pow_left₀ (div_nonneg (e.1 d) e.top.le) g _).trans ?_
  simp only [Function.comp_apply,← Real.exp_nat_mul,Real.exp_le_exp,mul_neg,neg_le_neg_iff]
  have t := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr z)
    (mul_pos p.rate (G i).pos).le
  linarith only [t]

#print axioms Tracks.power
#print axioms Tracks.weighted
#print axioms tail_power

end YMCS.Five.Exterior.Counts.Crossover
