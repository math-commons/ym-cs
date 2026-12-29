import SingleRoot

/-!
# A single strict signed inequality using three partition functions at every rank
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

lemma score3_eq (F : Box) (B : ℝ) :
    score3 F B = penalty F 0 + B*√(penalty F 1 - penalty F 0) := by
  simp [score3,penalty]

lemma raw3_eq (g : ℝ) (k : ℤ) (B : ℝ) (o : Mesh S) :
    raw3 g k B o = rawPenalty g k 0 o + B*√(rawPenalty g k 1 o - rawPenalty g k 0 o) := by
  simp [raw3,rawPenalty]

theorem raw3_limit (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S)
    (j : 0 < R) (B : ℝ) :
    Tendsto (raw3 g₂ k B) (shapeFilter S R (2,2)) (𝓝 (score3 (box P R) B)) := by
  have h := raw_penalty_limit a q i j
  rw [score3_eq]
  exact ((h 0).add (((h 1).sub (h 0)).sqrt.const_mul B)).congr
    fun o => (raw3_eq _ _ _ o).symm

theorem score3_limit (w : Uniform (Stress.rect P) z (log d)) (p : 0 < d) (B : ℝ) :
    Tendsto (fun L => score3 (box P L) B) atTop (𝓝 (d:ℝ)) := by
  have h := penalty_limit w p
  have t := (h 0).add (((h 1).sub (h 0)).sqrt.const_mul B)
  rw [sub_self,sqrt_zero,mul_zero,add_zero] at t
  exact t.congr fun L => (score3_eq _ _).symm

def Three (g : ℝ) (k : ℤ) (r : ℕ) (S B : ℝ) :=
  ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, C < r+1 ∧
    ∃ᶠ o in shapeFilter S R (2,2), raw3 g k B o ≤ C

theorem score3_late (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S)
    (h : Stable (Stress.rect P) r) (j : (r:ℝ) < C) (B : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ o in shapeFilter S R (2,2), raw3 g₂ k B o < C := by
  obtain ⟨_,d,p,v,w⟩ := h
  have z := (score3_limit w p B).eventually (gt_mem_nhds
    (lt_of_le_of_lt (Nat.cast_le.mpr v) j))
  filter_upwards [z,eventually_gt_atTop 0] with R b t
  exact (raw3_limit a q i t B).eventually (gt_mem_nhds b)

theorem score3_three (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S)
    (h : Stable (Stress.rect P) r) (B : ℝ) : Three g₂ k r S B := by
  obtain ⟨C,j,t⟩ := exists_between (show (r:ℝ)<r+1 by linarith)
  obtain ⟨R,p,v⟩ := ((eventually_gt_atTop 0).and (score3_late a q i h j B)).exists
  haveI : (shapeFilter S R (2,2)).NeBot :=
    thermal_samples i _ (cell_live p (by norm_num; positivity) (by norm_num; positivity))
  exact ⟨R,p,C,t,(v.mono fun _ k => le_of_lt k).frequently⟩

theorem Adequate.iff_three (h : Adequate r C) (a : Candidate g₂ k P)
    (q : 0 < g₂) (i : 0 < S) : Three g₂ k r S C ↔ Stable (Stress.rect P) r := by
  refine ⟨?_,fun w => score3_three a q i w C⟩
  rintro ⟨R,j,_,v,b⟩
  exact h a q j ((le_of_tendsto_of_frequently (raw3_limit a q i j C) b).trans_lt v)

theorem three_exact (o : 0 < r) :
    ∀ᶠ B in atTop, ∀ l : ℕ, ∀ S : ℝ, 0 < S →
      (Three 1 l r S B ↔ ThermalBound.Scalar l r) := by
  filter_upwards [adequate o] with B b
  intro l S i
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact (b.iff_three a one_pos i).trans (AlongTime.Window.standard_iff a)

theorem three_iff (o : 0 < r) (l : ℕ) (i : 0 < S) :
    (∀ B : ℝ, 0 < B → Three 1 l r S B) ↔ ThermalBound.Scalar l r := by
  obtain ⟨B,b,v⟩ := ((eventually_gt_atTop 0).and (three_exact o)).exists
  refine ⟨fun w => (v l S i).mp (w B b),fun w C _ => ?_⟩
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact score3_three a one_pos i ((AlongTime.Window.standard_iff a).mpr w) C

#print axioms score3_eq
#print axioms raw3_eq
#print axioms raw3_limit
#print axioms score3_limit
#print axioms score3_late
#print axioms score3_three
#print axioms Adequate.iff_three
#print axioms three_exact
#print axioms three_iff

end YMCS.Five.Exterior.OneSquare
