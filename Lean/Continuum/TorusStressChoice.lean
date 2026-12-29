import TorusStressFieldTest
import Mathlib.Data.Finset.Max
/-! Minimize a nonnegative measured loss over a growing finite list. No continuum values enter the choice. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

variable {B F : ι → ℝ → ℝ} {M : ι → ℝ}

variable {N : ι → ℕ} {A : ι → ℕ → ℝ} {C : ℕ → ℝ}

def pickIndex (A : ℕ → ℝ) (N : ℕ) : ℕ :=
  (Finset.exists_min_image (range (N+1)) A (nonempty_range_iff.mpr (by omega))).choose

lemma pickIndex_le (A : ℕ → ℝ) (N : ℕ) : pickIndex A N ≤ N :=
  Nat.le_of_lt_succ (mem_range.mp
    (Finset.exists_min_image (range (N+1)) A (nonempty_range_iff.mpr (by omega))).choose_spec.1)

lemma pickIndex_min (A : ℕ → ℝ) {i N : ℕ} (e : i ≤ N) :
    A (pickIndex A N) ≤ A i :=
  (Finset.exists_min_image (range (N+1)) A (nonempty_range_iff.mpr (by omega))).choose_spec.2
    _ (mem_range.mpr (Nat.lt_succ_of_le e))

theorem chosen_limit (a : ∀ i n, 0 ≤ A i n) (b : Tendsto N l atTop)
    (m : Tendsto C atTop (𝓝 0))
    (w : ∀ᶠ n in atTop, Tendsto (fun i => A i n) l (𝓝 (C n))) :
    Tendsto (fun i => A i (pickIndex (A i) (N i))) l (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro u h
    exact .of_forall fun i => h.trans_le (a i _)
  intro u h
  obtain ⟨n,j,p⟩ := ((m.eventually (gt_mem_nhds h)).and w).exists
  filter_upwards [p.eventually (gt_mem_nhds j),b.eventually (eventually_ge_atTop n)]
    with i d e
  exact lt_of_le_of_lt (pickIndex_min _ e) d

end YMCS.Marked.Stress
end
