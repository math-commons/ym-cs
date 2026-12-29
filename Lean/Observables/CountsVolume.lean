import CountsLarge

/-!
# Per-cell comparison on exact tilings of any shape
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

theorem Ready.volume (h : Ready β k r n M) (u : 0 < t) (v : 0 < x) (w : 0 < y) :
    ((t*x*y:ℕ):ℝ)*leafLog β k n n n - leafLog β k (t*n) (x*n) (y*n) ≤
      ((t*x*y:ℕ):ℝ)*(2*log (r+1:ℝ)) := by
  have a := h.pressure (Nat.le_mul_of_pos_left n u)
    (Nat.le_mul_of_pos_left n v) (Nat.le_mul_of_pos_left n w)
  rw [lowPressure,Pressure.perSite] at a
  have p := Pressure.two_pos_nat h.floor
  push_cast at a ⊢
  field_simp at a
  linarith only [a]

#print axioms Ready.volume

end YMCS.Five.Exterior.Counts
