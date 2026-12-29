import ThinPanel

/-!
# Passing a one-state occupancy test both ways through the cutoff
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Thin
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Strip.Cutoff Slab.Integrated Slab.AlongTime.Window
open scoped InnerProductSpace ComplexConjugate
variable {α prices : ℕ → ℝ} {H : Strip.Cutoff.Panel}
variable {T₀ : Tower α prices g₂ k R 2 2}

variable {W : ℕ → ℕ → ℝ} {f₀ : ℝ → ℝ} {u₀ : ℕ → ℝ}

lemma share_limit (d : Data f₀ W) (h : HeatList f₀ X) (p : 0 < t)
    (e : Tendsto u₀ atTop (𝓝 t)) (b : ∃ᶠ i in atTop, good (W i) (u₀ i) C) :
    mass (thermal X t) ≤ C := by
  rw [thermal_mass h p,div_le_iff₀ (rpow_pos_of_pos h.top _)]
  exact le_of_tendsto_of_tendsto_of_frequently (d.trace h p e).2
    (((tendsto_pi_nhds.mp (d.ordered h) 0).rpow e (.inr p)).const_mul C) b

lemma share_fine (d : Data f₀ W) (h : HeatList f₀ X) (p : 0 < t)
    (e : Tendsto u₀ atTop (𝓝 t)) (b : mass (thermal X t) < C) :
    ∀ᶠ i in atTop, good (W i) (u₀ i) C := by
  rw [thermal_mass h p,div_lt_iff₀ (rpow_pos_of_pos h.top _)] at b
  exact ((d.trace h p e).2.eventually_lt
    (((tendsto_pi_nhds.mp (d.ordered h) 0).rpow e (.inr p)).const_mul C) b).mono
    fun _ y => le_of_lt y

theorem trial_limit (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : 0 < R) (h : HeatList (fun t => box P R t 2 2) X)
    (p : 0 ≤ C) (b : 0 < t) (y : ∃ᶠ i in atTop, Trial T₀ t C i) :
    mass (thermal X t) ≤ C :=
  share_limit (T₀.data f j v a two_pos two_pos) h b (Strip.Cutoff.reading_limit j v a b)
    ((y.and_eventually (trial_iff f j v a h p t T₀)).mono fun _ w => w.2.mp w.1)

theorem trial_fine (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : 0 < R) (h : HeatList (fun t => box P R t 2 2) X)
    (p : 0 ≤ C) (b : 0 < t) (y : mass (thermal X t) < C)
    (T : Tower α prices g₂ k R 2 2) : ∀ᶠ i in atTop, Trial T t C i := by
  filter_upwards [trial_iff f j v a h p t T,share_fine (T.data f j v a two_pos two_pos)
    h b (Strip.Cutoff.reading_limit j v a b) y] with i e u
  exact e.mpr u

#print axioms share_limit
#print axioms share_fine
#print axioms trial_limit
#print axioms trial_fine

end YMCS.Five.Exterior.OneSquare.Thin
