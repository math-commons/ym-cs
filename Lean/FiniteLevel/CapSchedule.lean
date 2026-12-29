import EvenSchedule
/-!
# Logarithmic equivalence on each fixed Wilson box of an even schedule
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open SiteCut LocalDet.BulkFree
namespace Schedule
variable (B : Schedule)

def aspect (s : Shape3) : ℝ :=
  (max 1 s.2.1:ℕ) * (max 1 s.2.2:ℕ) * (max 1 s.1:ℕ) * (B.R/4)^3

lemma aspect_pos (s : Shape3) : 0 < B.aspect s := by
  unfold aspect
  have := B.pos
  positivity

lemma volume_eq (s : Shape3) (j : ℕ) :
    volume (B.lattice s j) = B.aspect s * B.coupling j ^ 3 := by
  have := B.pos
  unfold volume Torus.Site
  rw [Fintype.card_pi]
  simp only [ZMod.card,Axis,Fin.prod_univ_three]
  change (((max 1 s.2.1 * B.count j) * (max 1 s.2.2 * B.count j) *
      (max 1 s.1 * B.count j) : ℕ) : ℝ) = _
  simp only [Nat.cast_mul,aspect,coupling_eq]
  field_simp

theorem refinement (a : Even B.H) (s : Shape3) : Refinement (B.lattice s) B.coupling := by
  refine ⟨B.eventually_even a s,B.coupling_top,log (B.aspect s),Eventually.of_forall fun j => ?_⟩
  have h : 0 < B.coupling j := by
    rw [coupling_eq]; have := B.pos; have := B.count_pos j; positivity
  rw [volume_eq,Real.log_mul (B.aspect_pos s).ne' (by positivity),Real.log_pow]
  norm_num

def regularLogs (l j : ℕ) : Logs := fun s =>
  logCapped (B.lattice s j) (B.coupling j) l (SiteCut.penalty (B.coupling j))

theorem regular_limit (a : Even B.H) (l : ℕ) (s : Shape3) :
    Tendsto (fun j => B.regularLogs l j s - B.logs l j s) atTop (𝓝 0) :=
  (B.refinement a s).logs l

end Schedule

#print axioms Schedule.aspect_pos
#print axioms Schedule.volume_eq
#print axioms Schedule.refinement
#print axioms Schedule.regular_limit

end FiveBox
end YMCS.Marked.FiniteLevel
