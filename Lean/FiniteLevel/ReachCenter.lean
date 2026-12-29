import ReachOffset
/-!
# Ground energy in the last spatial direction controls a whole half-line
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Recenter
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

open Arc
def Centered (F : Box) (r : ℕ) (x b : ℝ) :=
  ∀ y, 1 ≤ y → 0 ≤ F 1 x y - y*b ∧ F 1 x y - y*b ≤ log (degree r)

lemma center (a : Trace F) (i : 1 ≤ x)
    (s : OneSquare.score (fun t => F t 1 x) (r+1) 1 ≤ (1/128:ℝ)^(r+1)) :
    ∃ b, Centered F r x b := by
  obtain ⟨Y,w⟩ := a.lists one_pos (one_pos.trans_le i)
  have e := Bridge.read_mass w s
  have m := log_le_log (one_pos.trans_le (mass_one (thermal_list w one_pos)))
    (e.trans (show (r:ℝ)+1/64 ≤ degree r by unfold degree; linarith))
  rw [log_mass w one_pos] at m
  refine ⟨log (Y 0),?_⟩
  intro y h
  have q := zero_lt_one.trans_le h
  rw [a.turn one_pos (one_pos.trans_le i) q]
  exact ⟨sub_nonneg.mpr (log_mass_nn w q),(log_mass_anti w one_pos h).trans m⟩

def tilt (F : Box) (r : ℕ) (x b t z : ℝ) := F t x (4*z) - t*(4*z*b+log (degree r))

lemma limits (c : Centered F r x b) (v : 1/4 ≤ z) :
    -log (degree r) ≤ tilt F r x b 1 z ∧ tilt F r x b 1 z ≤ 0 := by
  obtain ⟨g,k⟩ := c (4*z) (by linarith)
  unfold tilt
  constructor <;> linarith

lemma scale_bound (a : Trace F) (i : 1 ≤ x) (j : 1 ≤ t) (k : 0 < y) :
    F t x y ≤ t * F 1 x y := by
  have h := one_pos.trans_le i
  have u := one_pos.trans_le j
  have w := dens_anti a one_pos h k j le_rfl le_rfl
  unfold LimitRank.dens at w
  field_simp at w
  linarith

#print axioms center
#print axioms limits
#print axioms scale_bound
end YMCS.Marked.FiniteLevel.ThinDisk.Recenter
