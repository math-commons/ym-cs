import AdjacentUpper

/-!
# Removing the common price for arbitrary tick separations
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

def span (α : ℕ → ℝ) (R t : ℝ) (i : ℕ) := ticksAt α R (t/2) i + ticksAt α R (t/2) i

lemma span_pos (α : ℕ → ℝ) (R t : ℝ) (i : ℕ) : 0 < span α R t i :=
  add_pos (positive_ticks ..) (positive_ticks ..)

lemma span_limit (j : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (p : 0 < R)
    (b : 0 < t) : Tendsto (fun i => α i/R * span α R t i) atTop (𝓝 t) := by
  have z := Strip.Cutoff.reading_limit j e p (div_pos b two_pos)
  simpa only [Strip.Cutoff.reading,span,Nat.cast_add,mul_add,add_halves] using z.add z

lemma price (H : Strip.Cutoff.Panel) (p : 0 < δ) (i : 0 < m) (c : ℝ) :
    total H m ^ 2 ≤ C * total H (m+m) ↔
      traceAt (Strip.Cutoff.weights H c δ) (δ*m)^2 ≤
        C * traceAt (Strip.Cutoff.weights H c δ) (δ*m + δ*m) := by
  have k : δ*(m:ℝ)+δ*m = δ*((m+m:ℕ):ℝ) := by push_cast;ring
  rw [k,Strip.Cutoff.traceAt,Strip.Cutoff.traceAt,(power_sum p H c i).tsum_eq,
    (power_sum p H c (add_pos i i)).tsum_eq]
  rw [mul_pow,sq (exp _),← exp_add,
    show -(m:ℝ)*c + -(m:ℝ)*c = -((m+m:ℕ):ℝ)*c by push_cast;ring,
    mul_left_comm C,mul_le_mul_iff_right₀ (exp_pos _)]
  rfl

lemma double_fine (d : Data f W) (h : HeatList f X) (p : 0 < t)
    (e : Tendsto t₀ atTop (𝓝 t)) (b : Thin.countAt f t < C) :
    ∀ᶠ i in atTop, traceAt (W i) (t₀ i)^2 ≤ C * traceAt (W i) (t₀ i+t₀ i) := by
  rw [Thin.countAt,exp_sub,div_lt_iff₀ (exp_pos _),two_mul t,two_mul,exp_add,← sq] at b
  exact (((d.trace h p e).2.pow 2).eventually_lt
    ((d.trace h (add_pos p p) (e.add e)).2.const_mul C) b).mono fun _ a => le_of_lt a

#print axioms span_pos
#print axioms span_limit
#print axioms price
#print axioms double_fine

end YMCS.Five.Exterior.OneSquare.Gibbs.Adjacent
