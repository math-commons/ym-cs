import AdjacentMesh

/-!
# How all integer moments control the continuum thermal share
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

open Torus.Bridge.Chart
variable {β : ℝ} {a₀ b₀ : ℕ} {o : Mesh S}

lemma prob (h : HeatList (fun s => box P R s 2 2) X) (i : 0 < t) (v : 0 < n) :
    probMoment (box P (t*R)) (2/t,2/t) n =
      moments (thermal X t) n / mass (thermal X t)^n := by
  rw [probMoment,logPower,exp_sub,exp_nat_mul,moments_eq h i v,thermal_mass h i,div_pow]
  simp only [box,one_mul,show 2/t*(t*R) = 2*R by field_simp,mul_assoc (n:ℝ) t R]
  have e := rpow_pos_of_pos h.top t
  field_simp

lemma recover (a : UnitList w) (b : 0 ≤ C)
    (y : ∀ n : ℕ, 0 < n → 1 ≤ C^n * (moments w n / mass w^n)) : mass w ≤ C := by
  have d := one_pos.trans_le (mass_one a)
  by_contra! h
  have v := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg b d.le)
    ((div_lt_one d).mpr h)).mul_const (mass w)
  rw [zero_mul] at v
  apply (one_pos : (0:ℝ) < 1).not_ge
  apply ge_of_tendsto v
  filter_upwards [eventually_gt_atTop (0:ℕ)] with l i
  refine (y l i).trans ?_
  have k : moments w l ≤ mass w :=
    hasSum_le (fun u => pow_le_of_le_one (a.nn u) (at_most a u) i.ne')
      (powers_sum a i).hasSum a.sum.hasSum
  rw [div_pow,div_mul_eq_mul_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left k (pow_nonneg b l))
    (pow_nonneg d.le l)

theorem mass_cap (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S) (j : 0 < R)
    (h : HeatList (fun s => box P R s 2 2) X) (p : 0 < t) (c : 0 ≤ C)
    (w : ∃ᶠ o in Thin.meshes S R t, ∃ J, 0 < J ∧ AtMesh g₂ k o J C) :
    mass (thermal X t) ≤ C := by
  apply recover (thermal_list h p) c
  intro l z
  rw [← prob h p z]
  have e := raw_moment_limit (u:=(2/t,2/t)) q a (mul_pos p j) i
    (by dsimp; positivity) (by dsimp; positivity) z
  exact le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
    (e.const_mul (C^l)) (w.mono fun _ ⟨_,u,v⟩ => v.power q u c z)

#print axioms prob
#print axioms recover
#print axioms mass_cap

end YMCS.Five.Exterior.OneSquare.Gibbs.Adjacent
