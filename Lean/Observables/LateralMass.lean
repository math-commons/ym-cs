import LateralLimit

/-!
# Transfer from pressure normalization to the ground-normalized heat trace
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {G : ℕ → ℕ → ℝ}

variable {v w : ℕ}

open Pressure (latticePressure fixed_lattice perSite perSite_laws two_pos_nat)

variable {J N : ℕ}

lemma RangeCost.slope_abs (g : RangeCost β k r t J) (b : x ∈ Set.Icc t J)
    (c : y ∈ Set.Icc t J) :
    (J:ℝ)*|slope β k x y| ≤ 15*log (r+1:ℝ) := by
  have i := g.slope_le b c
  have h := excess_nonneg g.nn k (g.floor.trans g.high) (g.floor.trans b.1) (g.floor.trans c.1)
  rw [excess_line] at h
  have e := (Lattice.error_anti g.nn g.floor g.high k x y).trans (g.mass x b y c)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) J),← abs_mul,abs_le]
  constructor <;> linarith only [i,h,e,show 0 ≤ log (r+1:ℝ) from log_nonneg (by simp)]

lemma RangeCost.normalize (g : RangeCost β k r t J) (e : exp (stretch r M*t)*t ≤ (J:ℝ))
    (a : s ≤ K*t) (b : x ∈ Set.Icc t J) (c : y ∈ Set.Icc t J) :
    |excessAt β k s x y - Lattice.error β k s x y| ≤ K*toll r M t := by
  have w := (mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans (g.slope_abs b c)
  have z : (t:ℝ)*|slope β k x y| ≤ toll r M t := by
    rw [toll,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    linarith only [w]
  have q : (s:ℝ) ≤ K*(t:ℝ) := by exact_mod_cast a
  rw [excess_line,add_sub_cancel_right,abs_mul,abs_of_nonneg (Nat.cast_nonneg s)]
  exact (mul_le_mul_of_nonneg_right q (abs_nonneg _)).trans
    ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left z (by positivity)))

theorem Ready.squeeze (h : Ready β k r n M) (K : ℕ) :
    ∀ᶠ t in atTop, ∀ a ∈ Set.Icc t (K*t), ∀ b ∈ Set.Icc t (K*t), ∀ c ∈ Set.Icc t (K*t),
      Lattice.error β k a b c ∈ Set.Icc (diag β k (K*t) - 2*K*toll r M t)
        (diag β k t + 2*K*toll r M t) := by
  filter_upwards [h.reach_late K,h.between K] with t g w
  obtain ⟨J,i,j,q⟩ := g
  intro a u b v c y
  have e := w a u b v c y
  have l := abs_le.mp (i.normalize j u.2 ⟨v.1,v.2.trans q⟩ ⟨y.1,y.2.trans q⟩)
  constructor <;> linarith only [e.1,e.2,l]

#print axioms RangeCost.slope_abs
#print axioms RangeCost.normalize
#print axioms Ready.squeeze

end YMCS.Five.Exterior.Counts
