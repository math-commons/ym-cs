import PrimeProduct

/-!
# Uniform bounds on each fixed multiple of a growing box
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

lemma normalize (g : RangeCost β k d t J) (e : exp (stretch d M*t)*t ≤ (J:ℝ))
    (a : s ≤ u) (b : x ∈ Set.Icc t J) (c : y ∈ Set.Icc t J) :
    |excessAt β k s x y - Lattice.error β k s x y| ≤ u/(t:ℝ)*toll d M t := by
  have w := (mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans (g.slope_abs b c)
  have z : (t:ℝ)*|slope β k x y| ≤ toll d M t := by
    rw [toll,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    linarith only [w]
  have p : (t:ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by have := g.floor; omega)
  rw [excess_line,add_sub_cancel_right,abs_mul,abs_of_nonneg (Nat.cast_nonneg s)]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a) (abs_nonneg _)).trans ?_
  have r := mul_le_mul_of_nonneg_left z (show 0 ≤ (u:ℝ)/t from by positivity)
  rwa [← mul_assoc,div_mul_cancel₀ _ p] at r

lemma tail (g : RangeCost β k d t J) (h : Ready β k d n M)
    (r : n ≤ t) (a : 2*t ≤ s) (b : x ∈ Set.Icc t J) (c : y ∈ Set.Icc t J) :
    discarded β k d s x y ∈ Set.Icc (0:ℝ) (exp (-(M*t)) * (d+1:ℝ)) := by
  have e := valid (bare_valid k x y g.nn) (g.floor.trans (by omega : t ≤ s))
  refine ⟨tsum_nonneg fun _ => e.nn _,(h.cool_tail r a (r.trans b.1) (r.trans c.1)).trans ?_⟩
  rw [neg_mul]
  exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr (g.mass _ b _ c)).trans_eq
    (exp_log (by positivity))) (exp_pos _).le

def Fits (φ : Filter α) (L U T : α → ℕ) :=
  ∃ K : ℕ, ∀ᶠ i in φ, 2*L i ≤ T i ∧ T i ≤ K*U i

lemma Fits.scale (w : Fits φ L U T) (p : 0 < a) : Fits φ L U (fun i => a*T i) := by
  obtain ⟨K,b⟩ := w
  refine ⟨a*K,b.mono fun i e => ⟨e.1.trans (Nat.le_mul_of_pos_left _ p),?_⟩⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ e.2

#print axioms normalize
#print axioms tail
#print axioms Fits.scale

end YMCS.Five.Exterior.Counts.Crossover
