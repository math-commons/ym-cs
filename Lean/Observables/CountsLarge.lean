import CountsPressure

/-!
# Thermal bounds with one or two long spectators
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

open Pressure (two_pos_nat)

lemma short_pair (a : n ≤ t) :
    t ∈ Set.Icc n (2*t) ∧ 2*t ∈ Set.Icc n (2*t) :=
  ⟨⟨a,by omega⟩,⟨by omega,le_rfl⟩⟩

lemma charge (p : 2 ≤ t) (a : n ≤ t) (b : x ≤ j*n)
    (c : α ≤ ε) (d : B ≤ ε) (e : 0 ≤ ε)
    (f : (t:ℝ)*C ≤ (x:ℝ)*(2*α+B)) :
    C ≤ (j:ℝ)*(3*ε) := by
  have g : (x:ℝ) ≤ (j:ℝ)*t := by exact_mod_cast b.trans (Nat.mul_le_mul_left j a)
  apply le_of_mul_le_mul_left _ (two_pos_nat p)
  calc
    _ ≤ (x:ℝ)*(3*ε) := f.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ ≤ j*(t:ℝ)*(3*ε) := mul_le_mul_of_nonneg_right g (by positivity)
    _ = _ := by ring

lemma Ready.one (h : Ready β k r n M) (a : n ≤ t) (b : t ≤ x) (c : x ≤ j*n)
    (d : y ∈ Set.Icc n (2*t)) :
    Lattice.error β k t x y ≤ (j:ℝ)*(3*log (r+1:ℝ)) ∧
    Lattice.error β k t y x ≤ (j:ℝ)*(3*log (r+1:ℝ)) := by
  have v := h.floor.trans a
  obtain ⟨p,q⟩ := short_pair a
  have w : 0 ≤ log (r+1:ℝ) := log_nonneg (by simp)
  exact ⟨charge v a c (h.short a p d) (h.short a d q) w (Lattice.cross_x h.nn v b k y),
    charge v a c (h.short a d p) (h.short a q d) w (Lattice.cross_y h.nn v b k y)⟩

lemma Ready.two (h : Ready β k r n M) (a : n ≤ t) (b : t ≤ x) (c : x ≤ j*n)
    (d : t ≤ y) (e : y ≤ i*n) :
    Lattice.error β k t x y ≤ (j:ℝ)*i*(9*log (r+1:ℝ)) := by
  have v := h.floor.trans a
  obtain ⟨p,q⟩ := short_pair a
  have w : 0 ≤ log (r+1:ℝ) := log_nonneg (by simp)
  exact (charge v a c (h.one a d e p).2 (h.one a d e q).1
    (by positivity) (Lattice.cross_x h.nn v b k y)).trans_eq (by ring)

lemma shift (p : 0 ≤ β) (k : ℤ) (a : 2 ≤ t) (b : t ≤ s) (x y : ℕ) :
    leafLog β k t x y - (t:ℝ)/s*leafLog β k s x y ≤ Lattice.error β k t x y := by
  have u := two_pos_nat (a.trans b)
  have v := (density_bounds (bare_valid k x y p) a b).2
  change s*leafLog β k t x y - t*leafLog β k s x y ≤ s*Lattice.error β k t x y at v
  field_simp
  linarith only [v]

#print axioms short_pair
#print axioms charge
#print axioms Ready.one
#print axioms Ready.two
#print axioms shift

end YMCS.Five.Exterior.Counts
