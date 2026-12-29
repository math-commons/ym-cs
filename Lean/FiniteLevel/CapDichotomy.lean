import CapRank
/-!
# Lower bounds in the absence of thermal rank and a vanishing margin test
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight

namespace CapSignal
variable {l n m r : ℕ} {c : Free.Span} {C : ℝ} {P : Period → ℝ}


/-- Losing the rank ceiling forces every fixed time scale above the threshold
on sufficiently fine meshes. The onset of refinement may depend on n and m. -/
theorem lower_barrier (o : 0 < r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ l : ℕ, ¬ ThermalBound.Scalar l r →
      ∀ m : ℕ, ∀ᶠ j in atTop, ¬ pairBound l n m j (((r:ℝ)+1)*(1-(D*aspect n)^2)) := by
  obtain ⟨D,h⟩ := (Thin.enough o).exists
  refine ⟨D,h.1,?_⟩
  filter_upwards [aspect_zero.eventually Thin.short] with n b
  intro l no m
  rw [← not_frequently]
  intro w
  have z : passes l n (((r:ℝ)+1)*(1-(D*aspect n)^2)) := ⟨m,w⟩
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  obtain ⟨u,x⟩ := read_bound z p
  have e := (AlongTime.Window.standard_iff (l:=l) (r:=r) p).not.mpr no
  exact (Thin.floor h p one_pos e (scale_pos (regularGrid u) n) (aspect_pos n) b.2).not_ge x

def ceiling (r n : ℕ) := (r:ℝ)+1-aspect n

lemma beats_barrier (r : ℕ) (D : ℝ) :
    ∀ᶠ n in atTop, ceiling r n ≤ ((r:ℝ)+1)*(1-(D*aspect n)^2) := by
  have w : Tendsto aspect atTop (𝓝 0) := tendsto_nhdsWithin_iff.mp aspect_zero |>.1
  have t := w.const_mul (((r:ℝ)+1)*D^2)
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds zero_lt_one)] with n u
  have a : ((r:ℝ)+1)*D^2*aspect n < 1 := u
  unfold ceiling
  nlinarith only [mul_le_mul_of_nonneg_right a.le (aspect_pos n).le]

theorem moving_iff (o : 0 < r) :
    (∃ᶠ n in atTop, passes l n (ceiling r n)) ↔ ThermalBound.Scalar l r := by
  constructor
  · intro z
    by_contra no
    obtain ⟨D,_,h⟩ := lower_barrier o
    obtain ⟨n,q,b,t⟩ := (z.and_eventually (h.and (beats_barrier r D))).exists
    obtain ⟨m,u⟩ := q.mono t
    exact (not_frequently.mpr (b l no m)) u
  intro a
  have w : Tendsto aspect atTop (𝓝 0) := tendsto_nhdsWithin_iff.mp aspect_zero |>.1
  apply Eventually.frequently
  filter_upwards [aspect_zero.eventually Thin.short,
    w.eventually (gt_mem_nhds zero_lt_one)] with n b u
  have d : aspect n < 1 := u
  obtain ⟨m,h⟩ := (late_bound a (show (r:ℝ) < ceiling r n by unfold ceiling; linarith)
    (n:=n) b.2).exists
  exact ⟨m,h.frequently⟩

theorem divergent (h : ¬ ∃ r, ThermalBound.Scalar l r) (C : ℝ) :
    ∀ᶠ n in atTop, ∀ m : ℕ, ∀ᶠ j in atTop, ¬ pairBound l n m j C := by
  have y : ¬ ∃ᶠ n in atTop, passes l n C := fun v => h (bounded_iff.mp ⟨C,v⟩)
  filter_upwards [not_frequently.mp y] with n u
  intro m
  exact not_frequently.mp fun v => u ⟨m,v⟩

#print axioms lower_barrier
#print axioms beats_barrier
#print axioms moving_iff
#print axioms divergent

end CapSignal
end FiveBox
end YMCS.Marked.FiniteLevel
