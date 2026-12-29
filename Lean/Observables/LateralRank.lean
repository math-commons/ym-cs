import LateralUniform

/-!
# Integer stabilization of the thermodynamic rank at fixed mesh
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α A B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {G : ℕ → ℕ → ℝ}

variable {v w : ℕ}

open Pressure (latticePressure fixed_lattice perSite perSite_laws two_pos_nat)

variable {J N : ℕ}

lemma heat_sum (p : 0 ≤ β) (a : 2 ≤ t) (k : ℤ) (x y : ℕ) :
    HasSum (weights (bareList k β x y) t) (exp (Lattice.error β k t x y)) := by
  rw [← identify p k a]
  exact (valid (bare_valid k x y p) a).sum.hasSum

lemma heat_three (p : 0 ≤ β) (a : 2 ≤ t) (k : ℤ) (x y : ℕ) :
    Three (weights (bareList k β x y) t) (exp (Lattice.error β k t x y))
      (exp (Lattice.error β k (2*t) x y)) (exp (Lattice.error β k (3*t) x y)) := by
  have w := valid (bare_valid k x y p) a
  refine ⟨w.nn,w.order,heat_sum p a k x y,?_,?_⟩
  · simp only [weights,← pow_mul,Nat.mul_comm t 2]
    exact heat_sum p (show 2 ≤ 2*t by omega) k x y
  simp only [weights,← pow_mul,Nat.mul_comm t 3]
  exact heat_sum p (show 2 ≤ 3*t by omega) k x y

lemma Ready.small (h : Ready β k r n M) :
    ∀ᶠ t in atTop, weights (bareList k β t t) t r < 1/3 := by
  have v := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-M)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr h.rate))
  filter_upwards [eventually_ge_atTop n,v.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ)<1/3))] with t u e
  exact lt_of_le_of_lt (pow_le_pow_left₀ (div_nonneg ((bare_valid k t t h.nn).1 r)
    (bare_valid k t t h.nn).top.le) (h.gap u u le_rfl) t) e

theorem Ready.integer (h : Ready β k r n M) (w : Settles β k r M A) :
    ∃ d : ℕ, 0 < d ∧ d ≤ r ∧ exp A = d := by
  let V := (Finset.range (r+1)).image (fun d : ℕ => (d:ℝ))
  have b : exp A ∈ closure (V : Set ℝ) := by
    refine Metric.mem_closure_iff.mpr fun ε e => ?_
    obtain ⟨t,p,g,q⟩ := ((eventually_ge_atTop 2).and
      (h.small.and (h.flat w 3 (by decide) (ε/20) (by positivity)))).exists
    have i : t ∈ Set.Icc t (3*t) := ⟨le_rfl,by omega⟩
    obtain ⟨d,f,u⟩ := (heat_three h.nn p k t t).near (q _ i _ i _ i).le
      (q _ ⟨by omega,by omega⟩ _ i _ i).le (q _ ⟨by omega,le_rfl⟩ _ i _ i).le
    have a : d ≤ r := le_of_not_gt fun z => g.not_ge ((f r).mp z)
    refine ⟨↑d,mem_image.mpr ⟨d,mem_range.mpr (by omega),rfl⟩,?_⟩
    rw [Real.dist_eq,abs_sub_comm]
    linarith
  rw [V.finite_toSet.isClosed.closure_eq] at b
  obtain ⟨d,hd,eq⟩ := mem_image.mp b
  have m : 0 < (d:ℝ) := (exp_pos A).trans_eq eq.symm
  exact ⟨d,by exact_mod_cast m,Nat.le_of_lt_succ (mem_range.mp hd),eq.symm⟩

#print axioms heat_sum
#print axioms heat_three
#print axioms Ready.small
#print axioms Ready.integer

end YMCS.Five.Exterior.Counts
