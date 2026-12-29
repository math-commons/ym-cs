import SinglePhysical

/-!
# The signed one-square test and a version with no numerical tolerance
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

def Pass (g₂ : ℝ) (k : ℤ) (r : ℕ) (S R ε : ℝ) :=
  ∃ᶠ o in shapeFilter S R (2,2), rawExterior g₂ k r o ≤ ε

theorem Pass.limit (v : Pass g₂ k r S R ε) (a : Candidate g₂ k P)
    (q : 0 < g₂) (i : 0 < S) (j : 0 < R) :
    probExterior (box P R) r (2,2) ≤ ε :=
  le_of_tendsto_of_frequently
    (raw_exterior_limit (u:=(2,2)) q a j i (by norm_num) (by norm_num) r) v

theorem fine (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S) (e : 0 < ε)
    (v : Stable (Stress.rect P) r) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ o in shapeFilter S R (2,2), rawExterior g₂ k r o < ε := by
  filter_upwards [(square_limit_zero v).eventually (gt_mem_nhds e),
    eventually_gt_atTop 0] with R h j
  exact (raw_exterior_limit (u:=(2,2)) q a j i (by norm_num) (by norm_num) r).eventually
    (gt_mem_nhds h)

theorem late (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S) (e : 0 < ε)
    (v : Stable (Stress.rect P) r) : ∀ᶠ R : ℝ in atTop, Pass g₂ k r S R ε := by
  filter_upwards [fine a q i e v,eventually_gt_atTop 0] with R h j
  haveI : (shapeFilter S R (2,2)).NeBot :=
    thermal_samples i _ (cell_live j (by norm_num; positivity) (by norm_num; positivity))
  exact (h.mono fun _ u => le_of_lt u).frequently

theorem Sufficient.bare (h : Sufficient r ε) (e : 0 < ε) (a : Candidate g₂ k P)
    (q : 0 < g₂) (i : 0 < S) :
    (∃ R, 0 < R ∧ Pass g₂ k r S R ε) ↔ Stable (Stress.rect P) r := by
  refine ⟨fun ⟨_,u,b⟩ => h.rank a q u (b.limit a q i u),fun v => ?_⟩
  exact ((eventually_gt_atTop 0).and (late a q i e v)).exists

theorem infimum (o : 0 < r) (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S) :
    (∀ ε > 0, ∃ R, 0 < R ∧ Pass g₂ k r S R ε) ↔ Stable (Stress.rect P) r := by
  obtain ⟨ε,e,h⟩ := positive o
  exact ⟨fun b => (h.bare e a q i).mp (b ε e),
    fun v _ j => ((eventually_gt_atTop 0).and (late a q i j v)).exists⟩

theorem single_iff (o : 0 < r) (l : ℕ) (i : 0 < S) :
    (∀ ε > 0, ∃ R, 0 < R ∧ Pass 1 l r S R ε) ↔ ThermalBound.Scalar l r := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact (infimum o a one_pos i).trans (AlongTime.Window.standard_iff a)

theorem one_size (o : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ l : ℕ, ∀ S : ℝ, 0 < S →
      ((∃ R, 0 < R ∧ Pass 1 l r S R ε) ↔ ThermalBound.Scalar l r) := by
  obtain ⟨ε,e,h⟩ := positive o
  refine ⟨ε,e,fun l _ i => ?_⟩
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact (h.bare e a one_pos i).trans (AlongTime.Window.standard_iff a)

#print axioms Pass.limit
#print axioms fine
#print axioms late
#print axioms Sufficient.bare
#print axioms infimum
#print axioms single_iff
#print axioms one_size

end YMCS.Five.Exterior.OneSquare
