import ThinScalar

/-!
# The smallest signed inverse purity tends to the thermal rank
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

def offers (g : ℝ) (k : ℤ) (S t : ℝ) := {C : ℝ | Two g k S t C}
def best (g : ℝ) (k : ℤ) (S t : ℝ) := sInf (offers g k S t)

lemma above (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S)
    (p : 0 < t) (j : 0 < R) (e : reading (box P R) t < C) : Two g₂ k S t C := by
  haveI := live i j p
  exact ⟨_,j,((raw_limit a q i j p).eventually (gt_mem_nhds e)).frequently.mono
    fun _ y => le_of_lt y⟩

lemma lower (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S) (p : 0 < t)
    (h : ∀ R, 0 < R → C ≤ reading (box P R) t) : C ≤ best g₂ k S t := by
  obtain ⟨D,u⟩ := exists_gt (reading (box P 1) t)
  refine le_csInf ⟨D,above a q i p one_pos u⟩ ?_
  rintro _ ⟨_,j,b⟩
  exact (h _ j).trans (le_of_tendsto_of_frequently (raw_limit a q i j p) b)

lemma one (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S) (p : 0 < t) :
    1 ∈ lowerBounds (offers g₂ k S t) := by
  rintro _ ⟨_,j,b⟩
  obtain ⟨X,v⟩ := (unpriced q a j).lists two_pos two_pos
  exact ((mass_one (thermal_list v p)).trans (at_most_count v p)).trans
    (le_of_tendsto_of_frequently (raw_limit a q i j p) b)

theorem at_most_rank (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S)
    (w : Uniform (Stress.rect P) z (log d)) (o : 0 < d) (p : 0 < t) (b : t ≤ 1/2) :
    best g₂ k S t ≤ d := by
  by_contra! e
  obtain ⟨C,j,h⟩ := exists_between e
  obtain ⟨R,v,u⟩ := ((eventually_gt_atTop 0).and
    ((reading_limit w o p b).eventually (gt_mem_nhds j))).exists
  exact h.not_ge (csInf_le ⟨1,one a q i p⟩ (above a q i p v u))

theorem pinched (a : Candidate g₂ k P) (q : 0 < g₂)
    (w : Uniform (Stress.rect P) z (log d)) (o : 0 < d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ S, 0 < S → ∀ t, 0 < t → t ≤ 1/2 →
      d*(1-(B*t)^2) ≤ best g₂ k S t ∧ best g₂ k S t ≤ d := by
  rcases eq_or_ne d 1 with e|e
  · refine ⟨0,le_rfl,fun S i t p b => ⟨lower a q i p ?_,at_most_rank a q i w o p b⟩⟩
    intro R j
    obtain ⟨X,v⟩ := (unpriced q a j).lists two_pos two_pos
    simpa [e,reading] using (mass_one (thermal_list v p)).trans (at_most_count v p)
  obtain ⟨B,y⟩ := (enough (show 0 < d-1 by omega)).exists
  refine ⟨B,y.1,fun S i t p b => ⟨lower a q i p ?_,at_most_rank a q i w o p b⟩⟩
  intro R j
  have h : ¬ Stable (Stress.rect P) (d-1) := fun v => by have := min_rank w o v;omega
  have u := floor y a q h j p b
  rw [show ((d-1:ℕ):ℝ)+1 = d by exact_mod_cast Nat.sub_add_cancel o] at u
  exact u.le

#print axioms above
#print axioms lower
#print axioms one
#print axioms at_most_rank
#print axioms pinched

end YMCS.Five.Exterior.OneSquare.Thin
