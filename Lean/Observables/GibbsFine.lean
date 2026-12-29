import GibbsPanel

/-!
# A strict earlier trace comparison gives the one-step form under refinement
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Gibbs
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

variable {w₀ : ι → ℝ}

variable {μ : ℝ} {V₀ : Spectrum (Stress.rect P)}

open Strip.Cutoff Slab.Integrated
open scoped InnerProductSpace ComplexConjugate
variable {α prices : ℕ → ℝ} {H : Strip.Cutoff.Panel}
  {T₀ : Tower α prices g₂ k R x y} {q : ℝ}
  {E : Type} [AddCommGroup E] [Module ℂ E] {π₀ : Slab.V H →ₗ[ℂ] E}

variable {W : ℕ → ℕ → ℝ} {t₀ : ℕ → ℝ}

theorem panel_fine (j : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (p : 0 < R)
    (d : Data f T₀.list) (h : HeatList f X) (a : 0 ≤ ε)
    (b : (X r)^(1/4:ℝ) * exp (f (1/4)) < ε * exp (f (1/4+1/4))) :
    ∀ᶠ i in atTop, PanelTest T₀ r (ε^2) i := by
  have q : (0:ℝ) < 1/4 := by norm_num
  filter_upwards [late_warm j p d h,enough d h q (Strip.Cutoff.reading_limit j e p q) b]
    with i v k
  rw [Tower.list,Strip.Cutoff.reading] at k
  exact ((cancel _ (div_pos (j i) p) (positive_ticks α R (1/4) i) _).mpr k).previous
    v (positive_ticks ..) a

lemma earlier (h : HeatList f X) (j : 0 < t) (g : thermal X 1 r ≤ exp (-M))
    (b : exp (Rectangle.renyi f t (2*t) - M*t) < ε) :
    (X r)^t * exp (f t) < ε * exp (f (t+t)) := by
  have a := rpow_le_rpow ((thermal_list h one_pos).nn r) g j.le
  rw [thermal_power h,mul_one,thermal,div_le_iff₀ (rpow_pos_of_pos h.top _),← exp_mul] at a
  have u := (h.2.2 t j).summable.le_tsum 0 (fun i _ => rpow_nonneg (h.1 i) _)
  have v := u.trans_eq (h.2.2 t j).tsum_eq
  have k := a.trans (mul_le_mul_of_nonneg_left v (exp_pos _).le)
  apply (mul_le_mul_of_nonneg_right k (exp_pos _).le).trans_lt
  rw [Rectangle.doubling _ j] at b
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_right b (exp_pos _))
  rw [← exp_add,← exp_add,← exp_add,two_mul t]
  congr 1
  ring

#print axioms panel_fine
#print axioms earlier

end YMCS.Five.Exterior.OneSquare.Gibbs
