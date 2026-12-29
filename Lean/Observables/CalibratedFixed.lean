import CalibratedBudget

/-!
# Finite thermal rank implies arbitrarily small fixed cost for every tower
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

open scoped InnerProductSpace ComplexConjugate
open Strip.Cutoff
variable {α₀ w₀ : ℕ → ℝ} {m : ℕ} {H : Strip.Cutoff.Panel}

theorem eventual_cost (p : 0 < g) (a : Candidate g k P) (b : Profile α₀ w₀ g k P)
    (j : ∀ i, 0 < α₀ i) (t : Tendsto α₀ atTop (𝓝[>] 0)) (u : 0 < R)
    (c : 0 < C) (h : StableRank P) :
    ∀ᶠ n in atTop,
      let L := length R n
      ∀ T : Tower α₀ w₀ g k L 1 1, ∀ᶠ i in atTop,
        let m := ticksAt α₀ L (ratio n) i
        FormBound (T.panel i) m (exp (m*charge α₀ w₀ L i+C)) := by
  obtain ⟨V⟩ := spectra (Band.raw_trace p a)
  obtain ⟨z,d,q,v⟩ := h
  filter_upwards [(vanishing_cost a p V q v u).eventually (gt_mem_nhds c)] with n y
  dsimp only
  intro T
  have i := long u n
  have w := ((tendsto_const_nhds (x:=C)).div (Strip.Cutoff.reading_limit j t i
    (ratio_pos n)) (ratio_pos n).ne').rexp
  have z₀ := unit_top b j t i V (unpriced p a i) T
  have h₀ := z₀.eventually_lt w (exp_lt_exp.mpr ((lt_div_iff₀' (ratio_pos n)).mpr y))
  exact h₀.mono fun m v => (form_budget (positive_ticks _ _ _ _) (div_pos (j m) i)).mpr v.le

theorem fixed_cost_iff (p : 0 < g) (a : Candidate g k P) (b : Profile α₀ w₀ g k P)
    (j : ∀ i, 0 < α₀ i) (t : Tendsto α₀ atTop (𝓝[>] 0)) (u : 0 < R)
    (c : 0 < C) : FixedCost α₀ w₀ g k R C ↔ StableRank P := by
  refine ⟨FixedCost.rank p a b j t u,fun h => ?_⟩
  filter_upwards [eventual_cost p a b j t u c h] with n v
  obtain ⟨T⟩ := towers j p w₀ k (length R n) 1 1
  exact ⟨T,(v T).frequently⟩

theorem FixedCost.clovers (j : ∀ i, 0 < α₀ i) (t : Tendsto α₀ atTop (𝓝[>] 0))
    (u : 0 < R) (h : FixedCost α₀ (truePrice α₀ 1 l) 1 l R C) :
    ∃ d α, Ranked l d α := by
  obtain ⟨P,a,f,_⟩ := Descent.common_profile (l:ℤ) one_pos
  obtain ⟨_,d,q,v⟩ := h.rank one_pos a (any_profile a f j t) j t u
  exact ⟨d,clover_rank a q v⟩

#print axioms eventual_cost
#print axioms fixed_cost_iff
#print axioms FixedCost.clovers

end YMCS.Five.Exterior.Slab.AlongTime
