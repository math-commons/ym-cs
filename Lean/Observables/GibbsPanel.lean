import GibbsTrace

/-!
# The single-step criterion on a calibrated spatial rectangle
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

def half (α : ℕ → ℝ) (R : ℝ) (i : ℕ) := ticksAt α R (1/4) i + ticksAt α R (1/4) i

def PanelTest (T : Tower α prices g₂ k R x y) (r : ℕ) (ε : ℝ) (i : ℕ) :=
  Check (T.panel i) r (half α R i) ε

lemma half_pos (α : ℕ → ℝ) (R : ℝ) (i : ℕ) : 0 < half α R i :=
  add_pos (positive_ticks ..) (positive_ticks ..)

lemma half_limit (j : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (p : 0 < R) :
    Tendsto (fun i => α i/R * half α R i) atTop (𝓝 (1/2)) := by
  have z := Strip.Cutoff.reading_limit j e p (by norm_num : (0:ℝ) < 1/4)
  rw [show (1:ℝ)/2=1/4+1/4 by norm_num]
  simpa only [Strip.Cutoff.reading,half,Nat.cast_add,mul_add] using z.add z

theorem panel_limit (j : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (p : 0 < R)
    (d : Data f T₀.list) (h : HeatList f X) (y : 0 ≤ ε)
    (b : ∃ᶠ i in atTop, PanelTest T₀ r ε i) :
    fraction X r 1 ≤ ε := by
  have z := half_limit j e p
  have s : (X r)^(1/2:ℝ) * exp (f (1/2)) ≤ ε * exp (f (1/2+1/2)) := by
    refine necessary d h (by norm_num : (0:ℝ) < 1/2) z (b.mono fun i k => ?_)
    rw [Tower.list]
    exact (cancel _ (div_pos (j i) p) (half_pos α R i) _).mp (Check.next k (half_pos ..) y)
  simpa only [show (1:ℝ)/2+1/2=1 by norm_num] using trace_cost h (by norm_num : (0:ℝ) < 1/2) s

#print axioms half_pos
#print axioms half_limit
#print axioms panel_limit

end YMCS.Five.Exterior.OneSquare.Gibbs
