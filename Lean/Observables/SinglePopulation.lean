import SingleDraw

/-!
# Equivalence with capturing the thermal population on a square
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}

open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {v : ℝ × ℝ}

theorem pop_lower (w : HeatList (fun t => F t v.1 v.2) X) (r : ℕ) :
    fraction X r 1 ^ r ≤ ((r+1).factorial:ℝ) * probExterior F r v := by
  have a := thermal_list w one_pos
  have b := one_pos.trans_le (mass_one a)
  rw [probExterior,prob_scale w,inv_pow,mul_left_comm _ (_⁻¹),inv_mul_eq_div,
    le_div_iff₀ (pow_pos b _),fraction,div_pow,pow_succ]
  rw [← mul_assoc,div_mul_cancel₀ _ (pow_pos b _).ne',mul_comm]
  exact lower_draw a r

theorem pop_upper (w : HeatList (fun t => F t v.1 v.2) X) (r : ℕ) :
    (r.factorial:ℝ) * probExterior F r v ≤ fraction X r 1 := by
  have a := thermal_list w one_pos
  have b := one_pos.trans_le (mass_one a)
  rw [probExterior,prob_scale w,inv_pow,mul_left_comm _ (_⁻¹),inv_mul_le_iff₀ (pow_pos b _),
    fraction,pow_succ,mul_assoc,mul_div_cancel₀ _ b.ne',mul_comm (mass _ ^ _)]
  exact upper_draw a r

lemma diagonal_cover (e : 0 < ε) (h : Stable (Stress.rect P) r) :
    ∀ᶠ R : ℝ in atTop, ∀ X, HeatList (fun t => box P R t 2 2) X → fraction X r 1 < ε := by
  have v := (square_limit_zero h).const_mul ((r+1).factorial:ℝ)
  rw [mul_zero] at v
  filter_upwards [v.eventually (gt_mem_nhds (pow_pos e r))] with R u
  intro X w
  have b := (pop_lower (F:=box P R) (v:=(2,2)) w r).trans_lt u
  exact lt_of_not_ge fun d => b.not_ge (pow_le_pow_left₀ e.le d r)

def Captures (P : Period → ℝ) (r : ℕ) (R ε : ℝ) :=
  ∃ X, HeatList (fun t => box P R t 2 2) X ∧ fraction X r 1 ≤ ε

theorem Sufficient.population (v : Sufficient r ε) (a : Candidate g₂ k P)
    (q : 0 < g₂) (j : 0 < R) (w : Captures P r R ((r.factorial:ℝ)*ε)) :
    Stable (Stress.rect P) r := by
  obtain ⟨X,h,b⟩ := w
  exact v.rank a q j (le_of_mul_le_mul_left
    ((pop_upper (F:=box P R) (v:=(2,2)) h r).trans b) (by positivity))

theorem population_iff (o : 0 < r) (a : Candidate g₂ k P) (q : 0 < g₂) :
    (∀ ε > 0, ∃ R > 0, Captures P r R ε) ↔ Stable (Stress.rect P) r := by
  constructor
  · intro h
    obtain ⟨ε,e,v⟩ := positive o
    obtain ⟨_,j,w⟩ := h (r.factorial * ε) (by positivity)
    exact v.population a q j w
  intro h ε e
  obtain ⟨R,j,w⟩ := ((eventually_gt_atTop 0).and (diagonal_cover e h)).exists
  obtain ⟨X,l⟩ := (unpriced q a j).lists two_pos two_pos
  exact ⟨R,j,X,l,(w X l).le⟩

#print axioms pop_lower
#print axioms pop_upper
#print axioms diagonal_cover
#print axioms Sufficient.population
#print axioms population_iff

end YMCS.Five.Exterior.OneSquare
