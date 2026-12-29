import SingleOptimize

/-!
# Recovering the exact thermal rank by infima of signed cutoff readings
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

variable {N V u : ℝ} {w : ℕ → ℝ}

def quotes (g : ℝ) (k : ℤ) (S B : ℝ) : Set ℝ :=
  {C | ∃ R : ℝ, 0 < R ∧ ∃ᶠ o in shapeFilter S R (2,2), raw3 g k B o ≤ C}

def minimum3 (g : ℝ) (k : ℤ) (S B : ℝ) := sInf (quotes g k S B)

lemma quotes_above (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S) (j : 0 < R)
    (h : score3 (box P R) u < C) : C ∈ quotes g₂ k S u := by
  haveI : (shapeFilter S R (2,2)).NeBot :=
    thermal_samples i _ (cell_live j (by norm_num; positivity) (by norm_num; positivity))
  exact ⟨R,j,((raw3_limit a q i j u).eventually (gt_mem_nhds h)).frequently.mono
    fun _ v => le_of_lt v⟩

lemma quotes_lower (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S) (b : 0 ≤ u) :
    optimum P u ∈ lowerBounds (quotes g₂ k S u) := by
  rintro C ⟨R,j,h⟩
  exact (optimum_le a q b j).trans (le_of_tendsto_of_frequently (raw3_limit a q i j u) h)

theorem minimum3_eq (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S) (b : 0 ≤ u) :
    minimum3 g₂ k S u = optimum P u := by
  have z := quotes_lower a q i b
  obtain ⟨C,h⟩ := exists_gt (score3 (box P 1) u)
  have w : (quotes g₂ k S u).Nonempty := ⟨C,quotes_above a q i one_pos h⟩
  refine le_antisymm (le_optimum fun L j => ?_) (le_csInf w z)
  by_contra! m
  obtain ⟨v,d,e⟩ := exists_between m
  exact e.not_ge (csInf_le ⟨_,z⟩ (quotes_above a q i j d))

theorem signed_rank (l : ℕ) :
    (∃ d : ℕ, 0 < d ∧ (∀ᶠ B in atTop, ∀ S : ℝ, 0 < S → minimum3 1 l S B = d) ∧
      ∀ r, ThermalBound.Scalar l r ↔ d ≤ r) ∨
    (∀ C : ℝ, ∀ᶠ B in atTop, ∀ S : ℝ, 0 < S → C ≤ minimum3 1 l S B) := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  rcases dichotomy a one_pos with ⟨d,p,m,t⟩|h
  · refine Or.inl ⟨d,p,?_,fun r => (AlongTime.Window.standard_iff a).symm.trans (t r)⟩
    filter_upwards [m,eventually_ge_atTop 0] with B e b
    exact fun _ i => (minimum3_eq a one_pos i b).trans e
  refine Or.inr fun C => ?_
  filter_upwards [h.eventually (eventually_ge_atTop C),eventually_ge_atTop 0] with B e b
  exact fun _ i => e.trans_eq (minimum3_eq a one_pos i b).symm

#print axioms quotes_above
#print axioms quotes_lower
#print axioms minimum3_eq
#print axioms signed_rank

end YMCS.Five.Exterior.OneSquare
