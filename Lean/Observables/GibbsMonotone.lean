import GibbsValue

/-!
# Bounding a one-step Gibbs reference by longer differences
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

lemma product (H : Strip.Cutoff.Panel) (m n : ℕ) :
    ∑ i, ∑ j, ((basis H).e i^m*(basis H).e j^n + (basis H).e j^m*(basis H).e i^n) =
      2*(total H m * total H n) := by
  simp only [sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem increasing (p : warm H) (i : 0 < m) (j : m ≤ n) :
    mean H m ≤ mean H n := by
  rw [mean,mean,div_le_div_iff₀ (total_pos p i) (total_pos p (i.trans_le j)),mul_comm (total H (n+1))]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← product,← product]
  exact sum_le_sum fun a _ => sum_le_sum fun b _ => pair ((basis H).nn a) ((basis H).nn b) j

theorem future (p : warm H) (i : 0 < m) (n : ℕ) :
    mean H m ^ n * total H m ≤ total H (m+n) := by
  induction n with
  | zero => simp
  | succ n h =>
    have j : 0 < m+n := by omega
    rw [← Nat.add_assoc,step p j,pow_succ',mul_assoc]
    exact mul_le_mul (increasing p i (by omega)) h
      (mul_nonneg (pow_nonneg (mean_pos p i).le _) (total_pos p i).le) (mean_pos p j).le

theorem past (p : warm H) (i : 0 < m) (k : m+n ≤ j) :
    total H (m+n) ≤ mean H j ^ n * total H m := by
  induction n with
  | zero => simp
  | succ n h =>
    have y : 0 < m+n := by omega
    rw [← Nat.add_assoc,step p y,pow_succ',mul_assoc]
    exact mul_le_mul (increasing p y (by omega)) (h (by omega))
      (total_pos p y).le (mean_pos p (by omega)).le

#print axioms product
#print axioms increasing
#print axioms future
#print axioms past

end YMCS.Five.Exterior.OneSquare.Gibbs
