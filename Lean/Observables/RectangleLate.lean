import RectangleRay

/-!
# The continuum transfer on late spatial rectangles
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Rectangle
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D H K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

variable {w₀ : ι → ℝ}

variable {μ : ℝ} {V₀ : Spectrum (Stress.rect P)}

lemma line (V : Spectrum (Stress.rect P)) (j : 0 < R) (i : 0 < x) (k : 0 < y) :
    HeatList (fun t => box P R t x y) (atTime (V.L (x*R) (y*R)) R) :=
  heat_scale (V.heat _ _ (mul_pos i j) (mul_pos k j)) j

lemma bound (w : HeatList f X) (q : 0 < R)
    (h : 0 < X r → μ ≤ ShortTrace.energy X r - ShortTrace.energy X 0) :
    thermal (atTime X R) 1 r ≤ exp (-(μ*R)) := by
  simp only [thermal,atTime,rpow_one]
  rcases (w.1 r).eq_or_lt with e|e
  · rw [← e,zero_rpow q.ne',zero_div]
    exact (exp_pos _).le
  rw [← heat_term e,← heat_term w.top,← exp_sub,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (h e) q.le]

theorem gap (V : Spectrum (Stress.rect P)) (h : Stable (Stress.rect P) r) :
    ∃ μ > 0, ∀ K ≥ (1:ℝ), ∀ᶠ R : ℝ in atTop, ∀ x ∈ Set.Icc 1 K, ∀ y ∈ Set.Icc 1 K,
      thermal (atTime (V.L (x*R) (y*R)) R) 1 r ≤ exp (-(μ*R)) := by
  obtain ⟨z,d,μ,i,j,m,l,f⟩ := h.fast V.tr
  refine ⟨μ/2,half_pos m,?_⟩
  intro K k
  filter_upwards [eventually_gt_atTop 0,f.band i l V m k] with R o b
  have loc {t : ℝ} (a : t ∈ Set.Icc 1 K) : t*R ∈ Set.Icc R (K*R) :=
    ⟨le_mul_of_one_le_left o.le a.1,mul_le_mul_of_nonneg_right a.2 o.le⟩
  intro x u y v
  exact bound (V.heat _ _ (o.trans_le (loc u).1) (o.trans_le (loc v).1))
    o ((b _ (loc u) _ (loc v)).2 r j)

#print axioms line
#print axioms bound
#print axioms gap

end YMCS.Five.Exterior.OneSquare.Rectangle
