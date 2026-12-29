import GibbsOrder

/-!
# Longer powers bracket the one-step comparison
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

def Short (H : Strip.Cutoff.Panel) (r m : ℕ) (ε : ℝ) :=
  Strip.Cutoff.raw H r ^ m * total H m ≤ ε * total H (m+m)

lemma Check.next (w : Check H r m ε) (i : 0 < m) (e : 0 ≤ ε) : Short H r m ε := by
  have p := w.1
  have s := (check_iff p i).mp w
  have v := mul_le_mul_of_nonneg_right s (total_pos p i).le
  rw [mul_assoc] at v
  exact v.trans (mul_le_mul_of_nonneg_left (future p i m) e)

lemma Short.previous (w : Short H r m ε) (p : warm H) (i : 0 < m) (e : 0 ≤ ε) :
    Check H r (m+m) (ε^2) := by
  have b := w.trans (mul_le_mul_of_nonneg_left (past p i le_rfl) e)
  rw [← mul_assoc ε] at b
  have s := le_of_mul_le_mul_right b (total_pos p i)
  have t := pow_le_pow_left₀ (pow_nonneg (raw_nn H r) m) s 2
  rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_two] at t
  exact (check_iff p (by omega)).mpr t

def score (W : ℕ → ℝ) (r : ℕ) (t : ℝ) :=
  Strip.Cutoff.power W t r * traceAt W t

lemma cancel (H : Strip.Cutoff.Panel) (p : 0 < δ) (i : 0 < m) (c : ℝ) :
    Short H r m ε ↔
      score (Strip.Cutoff.weights H c δ) r (δ*m) ≤
        ε * traceAt (Strip.Cutoff.weights H c δ) (δ*m + δ*m) := by
  have k : δ*(m:ℝ)+δ*m = δ*((m+m:ℕ):ℝ) := by push_cast;ring
  rw [k,score,Strip.Cutoff.traceAt,Strip.Cutoff.traceAt,power_tick p,(power_sum p H c i).tsum_eq,
    (power_sum p H c (show 0 < m+m by omega)).tsum_eq]
  rw [mul_mul_mul_comm,← exp_add,show -(m:ℝ)*c + -(m:ℝ)*c = -((m+m:ℕ):ℝ)*c by push_cast;ring,
    mul_left_comm ε,mul_le_mul_iff_right₀ (exp_pos _)]
  rfl

#print axioms Check.next
#print axioms Short.previous
#print axioms cancel

end YMCS.Five.Exterior.OneSquare.Gibbs
