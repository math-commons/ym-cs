import CountsIterate

/-!
# Rank gap on arbitrary integer rectangles from one finite window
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

lemma bill (r : ℕ) (M : ℝ) (t : ℕ) : budget r M t ≤ (exp (-M)^t)^r := by
  rw [← exp_nat_mul,← exp_nat_mul,show (r:ℝ)*((t:ℝ)* -M) = -(r:ℝ)*M*t by ring]
  exact div_le_self (exp_pos _).le (one_le_pow₀ (fee_one r))

lemma Ready.top (h : Ready β k r n M)
    (a : x ∈ Set.Icc n (2*size r*(2^i*n))) (b : y ∈ Set.Icc n (2*size r*(2^i*n))) :
    unitWeight (bareList k β x y) r ≤ exp (-M) := by
  have p := h.floor.trans (Nat.le_mul_of_pos_left n (by positivity : 0 < 2^i))
  have z := (u_top (valid (bare_valid k x y h.nn) p) r).trans
    ((iterate h i x a y b).trans (bill r M _))
  have g := h.rank
  by_contra! no
  exact (pow_lt_pow_left₀ (pow_lt_pow_left₀ no (exp_pos _).le (by omega : 2^i*n ≠ 0))
    (by positivity) (by omega : r ≠ 0)).not_ge z

theorem Ready.gap (h : Ready β k r n M) (a : n ≤ x) (b : n ≤ y) (c : r ≤ j) :
    unitWeight (bareList k β x y) j ≤ exp (-M) := by
  let i := max x y
  have t := h.floor
  have p := Nat.lt_two_pow_self (n:=i)
  have u := Nat.le_mul_of_pos_right (2^i) (show 0 < n by omega)
  have w : i ≤ 2*size r*(2^i*n) := p.le.trans (u.trans (contains r _))
  have v := bare_valid k x y h.nn
  exact (div_le_div_of_nonneg_right (v.2.1 c) v.top.le).trans
    (h.top (i:=i) ⟨a,(le_max_left x y).trans w⟩ ⟨b,(le_max_right x y).trans w⟩)

#print axioms bill
#print axioms Ready.top
#print axioms Ready.gap

end YMCS.Five.Exterior.Counts
