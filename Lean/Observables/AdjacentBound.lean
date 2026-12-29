import AverageActual
import ThinTrial

/-!
# Two positive traces at arbitrary tick separation control the largest-state share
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

def Pass (H : Strip.Cutoff.Panel) (m j : ℕ) (C : ℝ) :=
  0 < total H m ∧ total H m ^ (m+j) ≤ C^j * total H (m+j)^m

lemma maximum_bound (H : Strip.Cutoff.Panel) (m j : ℕ) :
    total H (m+j) ≤ total H m * maximum H j := by
  rw [Gibbs.sum,Gibbs.sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((basis H).nn i) (Band.beyond (by simp [Band.first])) _)
    (pow_nonneg ((basis H).nn i) _)

lemma live (a : 0 < total H m) (i : 0 < m) : warm H := by
  by_contra! h
  have y : Strip.Cutoff.raw H 0 = 0 := le_antisymm (le_of_not_gt h) (raw_nn ..)
  have v := maximum_bound H 0 m
  rw [zero_add,maximum,y,zero_pow i.ne',mul_zero] at v
  exact a.not_ge v

theorem Pass.share (p : Pass H m j C) (i : 0 < m) (k : 0 < j) (c : 0 ≤ C) :
    Thin.Share H m C := by
  have a := live p.1 i
  have v : 0 < maximum H m := pow_pos a m
  apply (Thin.share_iff c i v).mpr
  change total H m ≤ _
  apply (pow_le_pow_iff_left₀ p.1.le (mul_nonneg c v.le) k.ne').mp
  apply le_of_mul_le_mul_left _ (pow_pos p.1 m)
  rw [← pow_add]
  refine p.2.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (total_pos a (by omega : 0 < m+j)).le (maximum_bound H m j) m)
    (pow_nonneg c j)).trans_eq ?_)
  rw [mul_pow,mul_pow,mul_left_comm,maximum,maximum,← pow_mul,Nat.mul_comm j m,pow_mul]

#print axioms maximum_bound
#print axioms live
#print axioms Pass.share

end YMCS.Five.Exterior.OneSquare.Gibbs.Adjacent
