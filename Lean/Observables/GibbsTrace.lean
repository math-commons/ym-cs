import GibbsLimit

/-!
# A bound on the first omitted weight times the earlier trace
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

lemma point (w : HeatList f X) (a : 0 < t) (i : ℕ) :
    thermal X (t+t) (i+r) ≤ thermal X t (i+r) * thermal X t r := by
  have d := thermal_list w a
  rw [thermal,Real.rpow_add_of_nonneg (w.1 _) a.le a.le,
    Real.rpow_add_of_nonneg (w.1 0) a.le a.le,← div_mul_div_comm]
  exact mul_le_mul_of_nonneg_left (d.order (Nat.le_add_left r i)) (d.nn _)

lemma lost (w : HeatList f X) (a : 0 < t) :
    tail X r (t+t) ≤ mass (thermal X t) * thermal X t r := by
  have j := thermal_list w a
  have s := (summable_nat_add_iff r).mpr (thermal_list w (add_pos a a)).sum
  exact (hasSum_le (point w a) s.hasSum
    (((summable_nat_add_iff r).mpr j.sum).hasSum.mul_right _)).trans
    (mul_le_mul_of_nonneg_right (Summable.tsum_le_tsum_of_inj
      (fun i => i+r) (fun _ _ e => Nat.add_right_cancel e) (fun i _ => j.nn i)
      (fun _ => le_rfl) ((summable_nat_add_iff r).mpr j.sum) j.sum) (j.nn _))

lemma trace_cost (w : HeatList f X) (a : 0 < t)
    (v : (X r)^t * exp (f t) ≤ ε * exp (f (t+t))) :
    fraction X r (t+t) ≤ ε := by
  have p := add_pos a a
  rw [fraction,div_le_iff₀ (one_pos.trans_le (mass_one (thermal_list w p)))]
  apply (lost w a).trans
  rw [mass,mass,(thermal_sum w a).tsum_eq,(thermal_sum w p).tsum_eq,thermal,
    div_mul_div_comm,mul_comm (exp (f t)),Real.rpow_add w.top,mul_div_assoc']
  have o := w.top
  exact div_le_div_of_nonneg_right v (by positivity)

#print axioms point
#print axioms lost
#print axioms trace_cost

end YMCS.Five.Exterior.OneSquare.Gibbs
