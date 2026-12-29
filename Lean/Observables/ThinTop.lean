import ThinDichotomy

/-!
# A fixed share of the trace in the top thermal state suffices
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Thin
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

def TopEnough (r : ℕ) (t C : ℝ) := 0 < t ∧ t ≤ 1/2 ∧
  ∀ {g : ℝ} {m : ℤ} {Q : Period → ℝ} {L : ℝ} {Y : ℕ → ℝ},
    Candidate g m Q → 0 < g → 0 < L → HeatList (fun u => box Q L u 2 2) Y →
    mass (thermal Y t) ≤ C → Stable (Stress.rect Q) r

lemma top_cap (e : UnitList w) (r : ℕ) : ((r:ℝ)+1)*w r ≤ mass w := by
  calc
    _ = ∑ _ ∈ range (r+1), w r := by simp
    _ ≤ ∑ i ∈ range (r+1), w i :=
      sum_le_sum fun i p => e.order (by have := mem_range.mp p;omega)
    _ ≤ _ := e.sum.sum_le_tsum _ (fun i _ => e.nn _)

lemma top_cover (a : HeatList f X) (h : 0 < t) (b : t ≤ 1/2)
    (u : 0 ≤ B) (v : mass (thermal X t) ≤ ((r:ℝ)+1)*(1-B*t)) :
    fraction X r 1 ≤ ((r:ℝ)+1)*exp (-B/2) := by
  have j := thermal_list a h
  have d : thermal X t r ≤ exp (-(B*t)) :=
    (le_of_mul_le_mul_left ((top_cap j r).trans v) (by positivity)).trans
      (by linarith only [add_one_le_exp (-(B*t))])
  have s := (summable_nat_add_iff r).mpr (thermal_list a one_pos).sum
  have p : mass (thermal X t) ≤ (r:ℝ)+1 :=
    v.trans (mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (mul_nonneg u h.le)))
  refine (div_le_self (tail_nonneg a r one_pos) (mass_one (thermal_list a one_pos))).trans ?_
  exact (hasSum_le (cool a h b u d) s.hasSum
    (((summable_nat_add_iff r).mpr j.sum).hasSum.mul_right _)).trans
    (mul_le_mul_of_nonneg_right ((Summable.tsum_le_tsum_of_inj
      (fun i => i+r) (fun _ _ e => Nat.add_right_cancel e) (fun i _ => j.nn i)
      (fun _ => le_rfl) ((summable_nat_add_iff r).mpr j.sum) j.sum).trans p) (exp_pos _).le)

theorem top_enough (o : 0 < r) (v : C < (r:ℝ)+1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, TopEnough r t C := by
  obtain ⟨ε,e,h⟩ := positive o
  have u : Tendsto (fun x : ℝ => x/2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have y := (tendsto_exp_neg_atTop_nhds_zero.comp u).const_mul ((r:ℝ)+1)
  rw [mul_zero] at y
  obtain ⟨B,p,j⟩ := ((eventually_ge_atTop 0).and (y.eventually
    (gt_mem_nhds (show 0 < r.factorial * ε by positivity)))).exists
  have s : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have f := ((s.const_mul B).const_sub 1).const_mul ((r:ℝ)+1)
  rw [mul_zero,sub_zero,mul_one] at f
  filter_upwards [short,f.eventually (lt_mem_nhds v)] with t b k
  refine ⟨b.1,b.2,?_⟩
  intro g m Q L Y a q i w z
  refine h.population a q i ⟨Y,w,(top_cover w b.1 b.2 p (z.trans k.le)).trans ?_⟩
  rw [neg_div]
  exact le_of_lt j

#print axioms top_cap
#print axioms top_cover
#print axioms top_enough

end YMCS.Five.Exterior.OneSquare.Thin
