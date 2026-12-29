import GibbsSqueeze

/-!
# Passing relative one-step bounds through the signed regulator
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

lemma score_limit (d : Data f W) (h : HeatList f X) (p : 0 < t)
    (e : Tendsto t₀ atTop (𝓝 t)) (r : ℕ) :
    Tendsto (fun i => score (W i) r (t₀ i)) atTop (𝓝 ((X r)^t * exp (f t))) :=
  ((tendsto_pi_nhds.mp (d.ordered h) r).rpow e (.inr p)).mul (d.trace h p e).2

lemma necessary (d : Data f W) (h : HeatList f X) (p : 0 < t)
    (e : Tendsto t₀ atTop (𝓝 t))
    (v : ∃ᶠ i in atTop, score (W i) r (t₀ i) ≤
      ε * Strip.Cutoff.traceAt (W i) (t₀ i + t₀ i)) :
    (X r)^t * exp (f t) ≤ ε * exp (f (t+t)) :=
  le_of_tendsto_of_tendsto_of_frequently (score_limit d h p e r)
    ((d.trace h (add_pos p p) (e.add e)).2.const_mul ε) v

lemma enough (d : Data f W) (h : HeatList f X) (p : 0 < t)
    (e : Tendsto t₀ atTop (𝓝 t)) (v : (X r)^t * exp (f t) < ε * exp (f (t+t))) :
    ∀ᶠ i in atTop, score (W i) r (t₀ i) ≤
      ε * Strip.Cutoff.traceAt (W i) (t₀ i + t₀ i) :=
  ((score_limit d h p e r).eventually_lt
    ((d.trace h (add_pos p p) (e.add e)).2.const_mul ε) v).mono fun _ a => le_of_lt a

lemma late_warm (j : ∀ i, 0 < α i) (a : 0 < R)
    (d : Data f T₀.list) (h : HeatList f X) :
    ∀ᶠ i in atTop, warm (T₀.panel i) := by
  filter_upwards [(tendsto_pi_nhds.mp (d.ordered h) 0).eventually (lt_mem_nhds h.top)]
    with i o
  rcases (raw_nn (T₀.panel i) 0).eq_or_lt with k|k
  · have b : 0 < α i / R := div_pos (j i) a
    simp only [Tower.list,Strip.Cutoff.weights,← k,mul_zero,
      Real.zero_rpow (by positivity : 1 / (α i / R) ≠ 0),lt_self_iff_false] at o
  exact k

#print axioms score_limit
#print axioms necessary
#print axioms enough
#print axioms late_warm

end YMCS.Five.Exterior.OneSquare.Gibbs
