import PackReserve
/-!
# Stabilization after finitely many iterations with the smaller reserve
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Pack

theorem stabilization (S : Spectrum F) (hr : 0 < r)
    (h : S.test r 1 (reserve r 0)) : Stable F r := by
  obtain ⟨N,d⟩ := reserve_entry r
  have p : 0 < (2:ℝ)^N := by positivity
  have v := expanding_of_patch (S:=S) hr p (fun _ hx _ hy => (iterate S hr h N _ hx _ hy).trans d)
  obtain ⟨z,w⟩ := v.pressure p
  obtain ⟨A,_,l⟩ := v.cube_limit p w
  have q := v.uniform p w l
  obtain ⟨d,i,j,e⟩ := v.integer p w q
  exact ⟨z,d,i,j,by rwa [← e,log_exp]⟩

def need (r : ℕ) := max 0 (log (upper r ^ (r+1) / reserve r 0))

lemma need_nn (r : ℕ) : 0 ≤ need r := le_max_left _ _

lemma need_fits (r : ℕ) : upper r ^ (r+1) * exp (-need r) ≤ reserve r 0 := by
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm (reserve r 0)]
  apply (div_le_iff₀ (reserve_pos _ _)).mp
  apply (log_le_iff_le_exp (div_pos (pow_pos
    (div_pos (one_pos.trans_le (degree_one _)) (exp_pos _)) _) (reserve_pos _ _))).mp
  exact le_max_right _ _

open FiveBox FiveBox.CapSignal

def threshold (r : ℕ) := Arc.height r (need r)

lemma localized (a : Arc.Short F r (aspect n/4)) (h : threshold r ≤ n)
    (i : x ∈ Set.Icc 1 (2*degree r)) (j : y ∈ Set.Icc 1 (2*degree r)) :
    OneSquare.score (fun t => F t x y) (r+1) 1 ≤ reserve r 0 := by
  rw [← paid_score,score_wedge]
  obtain ⟨l,k⟩ := Arc.fits_height (need_nn _) h
  have b := (le_abs_self _).trans (a.spread l (need_nn _) k i j)
  have w := ((paid_trace a.trace r).lists (zero_lt_one.trans_le i.1)
    (zero_lt_one.trans_le j.1)).choose_spec
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (paid_scale a.trace i j) _) b
    (wedge_nn w one_pos _) (pow_nonneg (div_nonneg (zero_le_one.trans (degree_one _))
      (exp_pos _).le) _)).trans (need_fits r)

theorem trigger (o : 0 < r) (h : threshold r ≤ n) : Arc.EnoughAt r n := by
  intro F a
  obtain ⟨S⟩ := spectra a.trace
  refine stabilization S o ?_
  intro x i y j
  have w := S.heat _ _ (mul_pos (one_pos.trans_le i.1) one_pos)
    (mul_pos (one_pos.trans_le j.1) one_pos)
  simp only [Spectrum.value,mul_one] at w ⊢
  have z := localized a h i j
  have d : reserve r 0 < 1 := by simpa using reserve_small r 0 (Nat.zero_le 4)
  exact (restore w one_pos (Nat.succ_pos r) (z.trans_lt d)).2.trans z

#print axioms stabilization
#print axioms need_nn
#print axioms need_fits
#print axioms localized
#print axioms trigger
end Pack
end YMCS.Marked.FiniteLevel.ThinDisk
