import SingleThree

/-!
# Integer stabilization of a three-trace variational problem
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

def values (P : Period → ℝ) (B : ℝ) :=
  (fun R => score3 (box P R) B) '' Set.Ioi (0:ℝ)

def optimum (P : Period → ℝ) (B : ℝ) := sInf (values P B)

lemma feasible (P : Period → ℝ) (B : ℝ) : (values P B).Nonempty :=
  ⟨_,1,Set.mem_Ioi.mpr one_pos,rfl⟩

lemma le_optimum (h : ∀ R : ℝ, 0 < R → C ≤ score3 (box P R) u) : C ≤ optimum P u :=
  le_csInf (feasible _ _) fun _ ⟨R,j,t⟩ => t ▸ h R j

lemma one_optimum (a : Candidate g₂ k P) (q : 0 < g₂) (b : 0 ≤ u) : 1 ≤ optimum P u :=
  le_optimum fun _ j => one_score3 (unpriced q a j) b

lemma optimum_le (a : Candidate g₂ k P) (q : 0 < g₂) (b : 0 ≤ u) (i : 0 < R) :
    optimum P u ≤ score3 (box P R) u := by
  have h : BddBelow (values P u) := by
    refine ⟨1,?_⟩
    rintro _ ⟨L,j,rfl⟩
    exact one_score3 (unpriced q a j) b
  exact csInf_le h ⟨R,i,rfl⟩

lemma optimum_mono (a : Candidate g₂ k P) (q : 0 < g₂) (b : 0 ≤ u) (h : u ≤ C) :
    optimum P u ≤ optimum P C :=
  le_optimum fun _ j => (optimum_le a q b j).trans (score3_mono _ h)

lemma optimum_rank (a : Candidate g₂ k P) (q : 0 < g₂) (b : 0 ≤ u)
    (w : Uniform (Stress.rect P) z (log d)) (p : 0 < d) : optimum P u ≤ d :=
  ge_of_tendsto (score3_limit w p u)
    ((eventually_gt_atTop 0).mono fun _ j => optimum_le a q b j)

lemma min_rank (w : Uniform (Stress.rect P) z (log d)) (p : 0 < d)
    (v : Stable (Stress.rect P) r) : d ≤ r := by
  obtain ⟨_,m,i,j,l⟩ := v
  have e := tendsto_nhds_unique (score3_limit w p 0) (score3_limit l i 0)
  exact (Nat.cast_injective e).le.trans j

theorem integer_optimum (a : Candidate g₂ k P) (q : 0 < g₂)
    (w : Uniform (Stress.rect P) z (log d)) (p : 0 < d) :
    ∀ᶠ B in atTop, optimum P B = (d:ℝ) := by
  by_cases j : d = 1
  · filter_upwards [eventually_ge_atTop 0] with B b
    exact le_antisymm (optimum_rank a q b w p) (by simpa [j] using one_optimum a q b)
  filter_upwards [eventually_ge_atTop 0,adequate (show 0 < d-1 by omega)] with B b t
  refine le_antisymm (optimum_rank a q b w p) (le_optimum fun L i => ?_)
  by_contra! h
  have e : ((d-1:ℕ):ℝ)+1 = d := by exact_mod_cast Nat.sub_add_cancel p
  have c := min_rank w p (t a q i (h.trans_eq e.symm))
  omega

theorem unbounded_optimum (a : Candidate g₂ k P) (q : 0 < g₂)
    (w : ∀ r, ¬ Stable (Stress.rect P) r) : Tendsto (optimum P) atTop atTop := by
  refine tendsto_atTop.2 fun C => ?_
  obtain ⟨r,j⟩ := exists_nat_gt C
  filter_upwards [adequate (Nat.succ_pos r)] with B b
  refine le_optimum fun L i => ?_
  have e : ((r+1:ℕ):ℝ)+1 ≤ score3 (box P L) B :=
    le_of_not_gt fun h => w _ (b a q i h)
  push_cast at e
  linarith

theorem dichotomy (a : Candidate g₂ k P) (q : 0 < g₂) :
    (∃ d : ℕ, 0 < d ∧ (∀ᶠ B in atTop, optimum P B = (d:ℝ)) ∧
      ∀ r, Stable (Stress.rect P) r ↔ d ≤ r) ∨ Tendsto (optimum P) atTop atTop := by
  by_cases h : ∃ r, Stable (Stress.rect P) r
  · obtain ⟨_,z,d,p,_,w⟩ := h
    exact Or.inl ⟨d,p,integer_optimum a q w p,fun _ =>
      ⟨min_rank w p,fun j => ⟨z,d,p,j,w⟩⟩⟩
  exact Or.inr (unbounded_optimum a q (not_exists.mp h))

#print axioms feasible
#print axioms le_optimum
#print axioms one_optimum
#print axioms optimum_le
#print axioms optimum_mono
#print axioms optimum_rank
#print axioms min_rank
#print axioms integer_optimum
#print axioms unbounded_optimum
#print axioms dichotomy

end YMCS.Five.Exterior.OneSquare
