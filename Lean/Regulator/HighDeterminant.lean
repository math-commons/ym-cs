import DisplacementBall

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open WilsonFree YMCS.Ward.Path
variable {r K ρ η d : ℝ}

structure WindowBox (r K ρ η d : ℝ) : Prop where
  window : Window r K ρ η
  pd : 0 < d
  reach : ∀ {l : ℕ+} {M : Shape} {U : Field (fine l M)}, Small (η/2) U →
    ∀ {Y : Space2 l M}, Box d Y → Small η (displace l M U Y.ofLp)

theorem window_box : ∃ r K ρ η d, WindowBox r K ρ η d := by
  obtain ⟨r,K,ρ,η,h⟩ := window_exists
  obtain ⟨d,p,u⟩ := move_box h.pos
  exact ⟨r,K,ρ,η,d,h,p,u⟩

variable (w : WindowBox r K ρ η d) {U : Field (fine l M)}
  {k : ℤ} {F : Site (fine l M) → Family (fine l M)}
  (f : RootLaw (fine l M) k r K ρ F)

def localDelta (w : WindowBox r K ρ η d) (F : Site (fine l M) → Family (fine l M))
    (h : Small (η/2) U) {Y : Space2 l M} (b : Box d Y) :=
  localValue w.window F (small_mono h (half_lt_self w.window.pos).le) (w.reach h b)

include f w

theorem actual_variation (h : Small (η/2) U) {Y : Space2 l M} (b : Box d Y) :
    determinant k U ≠ 0 ∧ determinant k (displace l M U Y.ofLp) ≠ 0 ∧
    Complex.exp (∑ x, localDelta w F h b x) =
      determinant k (displace l M U Y.ofLp) / determinant k U := by
  have a := small_mono h (half_lt_self w.window.pos).le
  exact ⟨physical_nz w.window a k,physical_nz w.window (w.reach h b) k,
    physical_exp w.window f a (w.reach h b)⟩

theorem actual_frame (g : Frames M) (h : Small (η/2) U)
    (p : Small (η/2) (rotate (expand l M g) U)) {Y : Space2 l M} (b : Box d Y)
    (x : Site (fine l M)) :
    localDelta w F p (box_change b g) x = localDelta w F h b x := by
  unfold localDelta
  have u := w.reach p (box_change b g)
  have o := w.reach h b
  have e := raw g Y (U := U)
  have t : Small η (rotate (expand l M g) (displace l M U Y.ofLp)) := by rw [← e]; exact u
  have i := physical_pair w.window f (expand l M g)
    (small_mono h (half_lt_self w.window.pos).le) o
    (small_mono p (half_lt_self w.window.pos).le) t x
  have a {Z Z' : Field (fine l M)} (r : Small η Z) (s : Small η Z') (e : Z = Z') :
      localValue w.window F (small_mono p (half_lt_self w.window.pos).le) r x =
      localValue w.window F (small_mono p (half_lt_self w.window.pos).le) s x := by
    subst Z'
    rfl
  exact (a u t e).trans i


end
end YMCS.Torus.Vacuum.Slice
