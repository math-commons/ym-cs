import AdjacentLimit

/-!
# A common fine cutoff for all later time counts
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Gibbs.Adjacent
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


variable {T₁ : Tower α prices g₂ k R 2 2}
open Slab.AlongTime.Window (maximum)

def Test (α prices : ℕ → ℝ) (g₂ : ℝ) (k : ℤ) (t C : ℝ) (J : ℕ → ℕ) :=
  ∃ R, 0 < R ∧ ∃ T : Tower α prices g₂ k R 2 2,
    ∃ᶠ i in atTop, Pass (T.panel i) (span α R t i) (J i) C

theorem share_at (j : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (p : 0 < R)
    (d : Data f T₁.list) (h : HeatList f X) (b : 0 < t) (c : 0 ≤ C)
    (v : ∃ᶠ i in atTop, Thin.Share (T₁.panel i) (span α R t i) C) :
    mass (thermal X t) ≤ C := by
  refine Thin.share_limit d h b (span_limit j e p b)
    ((v.and_eventually (late_warm j p d h)).mono fun i a => ?_)
  rw [Tower.list,Thin.price_free _ _ _ (div_pos (j i) p) (span_pos ..)]
  exact (Thin.share_iff c (span_pos ..) (pow_pos a.2 _)).mp a.1

theorem every (j : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (p : 0 < R)
    (d : Data f T₁.list) (h : HeatList f X) (b : 0 < t) (c : 0 ≤ C)
    (v : Thin.countAt f (t/2) < C) :
    ∀ᶠ i in atTop, ∀ J, Pass (T₁.panel i) (span α R t i) J C := by
  have q := div_pos b two_pos
  filter_upwards [double_fine d h q (Strip.Cutoff.reading_limit j e p q) v,late_warm j p d h]
    with i a w J
  apply from_double w (positive_ticks ..) c
  rw [Tower.list,Strip.Cutoff.reading] at a
  exact (price _ (div_pos (j i) p) (positive_ticks ..) _).mpr a

#print axioms share_at
#print axioms every

end YMCS.Five.Exterior.OneSquare.Gibbs.Adjacent
