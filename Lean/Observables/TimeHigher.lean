import TimeSubtract

/-!
# Higher connected responses from signed moments without a cutoff rate
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}

theorem higher (a : Fine A l) (d : Smooth f) (w : movingLimit A l B f)
    (e : ∀ i, TwoStep (B i) (Y i)) (u : 2 ≤ r) :
    movingLimit A l (diffs A B r) (fun t => (-1:ℝ)^r * iteratedDeriv r f t) := by
  let J := ticks A 1
  let C := fun i => B i (J i) / (A i * J i)
  have y : tracks A l J 1 := ticks_limit a.1 a.2 one_pos
  have v : Tendsto C l (𝓝 (f 1)) := by
    have z : Tendsto (fun i => A i * J i) l (𝓝 1) := y
    have q := (w 1 one_pos J y).div z one_ne_zero
    rw [div_one] at q
    exact q
  have z : ∀ᶠ i in l, Positive (fun m => exp (adjust B (fun i => A i*C i) i m)) := by
    filter_upwards [many a.2 y one_pos 2] with i h
    have x : A i * C i = B i (J i) / J i := by
      unfold C
      have c := a.1 i
      have b : 0 < (J i:ℝ) := by exact_mod_cast (by omega : 0 < J i)
      field_simp
    rw [show adjust B (fun i => A i*C i) i = anchor (B i) (J i) by
      funext m;rw [adjust,x];rfl]
    exact normalized (e i) h
  have z₀ : Smooth (fun t => f t - t*f 1) :=
    fun t p => (d t p).sub (contDiffAt_id.mul contDiffAt_const)
  intro t p N g
  have h := log_orders a z₀ (adjusted v w) z r _ p _ g
  simp only [cancel d (f 1) u p] at h
  refine h.congr' ?_
  filter_upwards [many a.2 g p 2] with i o
  exact unchanged A B _ (fun i => A i*C i) i (fun _ _ => rfl) u o

#print axioms higher

end YMCS.Marked.Stress.Time
