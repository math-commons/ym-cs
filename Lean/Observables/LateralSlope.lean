import LateralBulk

/-!
# Three shortenings bound the excess and its spectral slope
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

structure RangeCost (β : ℝ) (k : ℤ) (r t J : ℕ) : Prop where
  nn : 0 ≤ β
  floor : 2 ≤ t
  high : t ≤ J
  corner : excessAt β k J J J ≤ 2*log (r+1:ℝ)
  mass : ∀ x ∈ Set.Icc t J, ∀ y ∈ Set.Icc t J, Lattice.error β k t x y ≤ log (r+1:ℝ)

theorem Ready.range (h : Ready β k r n M) (i : ℕ) :
    RangeCost β k r (2^i*n) (farCount r M (2^i*n)) := by
  have w : n ≤ 2^i*n := Nat.le_mul_of_pos_left _ (by positivity)
  exact ⟨h.nn,h.floor.trans w,far_ge ..,h.cube_cost (w.trans (far_ge ..)),
    fun _ a _ b => h.lateral ⟨w.trans a.1,a.2⟩ ⟨w.trans b.1,b.2⟩⟩

lemma RangeCost.shorten (g : RangeCost β k r t J) (a : s ∈ Set.Icc t J)
    (b : x ∈ Set.Icc t J) (c : y ∈ Set.Icc t J) (p : 0 ≤ C)
    (w : excessAt β k J x y ≤ C) : excessAt β k s x y ≤ C + log (r+1:ℝ) := by
  rw [excess_line] at w ⊢
  refine add_le_add ?_ ((Lattice.error_anti g.nn g.floor a.1 k x y).trans (g.mass x b y c))
  rcases le_total 0 (slope β k x y) with i|i
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a.2) i).trans
      ((le_add_of_nonneg_right (Lattice.error_nn g.nn (g.floor.trans g.high) k x y)).trans w)
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) i).trans p

theorem RangeCost.upper (g : RangeCost β k r t J) (a : s ∈ Set.Icc t J)
    (b : x ∈ Set.Icc t J) (c : y ∈ Set.Icc t J) :
    excessAt β k s x y ≤ 5*log (r+1:ℝ) := by
  have d : J ∈ Set.Icc t J := ⟨g.high,le_rfl⟩
  have p : 0 ≤ log (r+1:ℝ) := log_nonneg (by simp)
  have i := g.shorten c d d (by positivity) g.corner
  rw [excess_rotate β k y J J,excess_rotate β k J J y] at i
  have j := g.shorten b c d (by positivity) i
  rw [← excess_rotate β k J x y] at j
  have w := g.shorten a b c (by positivity) j
  linarith only [w]

lemma RangeCost.slope_le (g : RangeCost β k r t J) (b : x ∈ Set.Icc t J)
    (c : y ∈ Set.Icc t J) :
    (J:ℝ)*slope β k x y ≤ 5*log (r+1:ℝ) := by
  have v := g.upper ⟨g.high,le_rfl⟩ b c
  rw [excess_line] at v
  exact (le_add_of_nonneg_right (Lattice.error_nn g.nn (g.floor.trans g.high) k x y)).trans v

#print axioms Ready.range
#print axioms RangeCost.shorten
#print axioms RangeCost.upper
#print axioms RangeCost.slope_le

end YMCS.Five.Exterior.Counts
