import SignedFivePolynomial
/-! The unexpanded term vanishes on every configuration with at most d failed faces. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}
variable {n : ℕ} {B u : ℝ} {y : Fin m → Site M} {P : Fin m → Comparison.Test M}
variable {A : Fin n → Field (Cells.fine l M) → ℂ} {z : Fin n → Site (Cells.fine l M)}
variable {q : Mesh 1} {j : ℕ}

def badNumber (t : ℝ) (V : Field M) :=
  (univ.filter (fun e : Faces M =>
    t < Vacuum.defect (Torus.face V e.1 (e.2+1) (e.2+2)))).card

lemma count_eq (V : Field M) (t : ℝ) : failures t V = (badNumber t V:ℝ) := by
  rw [failures,badNumber,← sum_boole]
  simp only [Forest.badFace,Comparison.Test.restrict,Comparison.Test.sure,Set.indicator,Set.mem_setOf_eq]

lemma count_flat (V : Field M) (b : 0 ≤ t) : badNumber t V = 0 ↔ flat t V := by
  constructor
  · intro e
    apply flat_cyclic _ b
    intro d
    by_contra! a
    have j : 0 < badNumber t V := card_pos.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,a⟩⟩
    omega
  intro f
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  exact fun i h => (not_lt_of_ge (f _ _ _)) (mem_filter.mp h).2

def unresolved (d : ℕ) (t : ℝ) (V : Field M) :=
  if d < badNumber t V then sieve d (failures t V) else 0

lemma off_union (d : ℕ) (b : 0 ≤ t) (V : Field M) :
    (Forest.exterior M t).w V - unresolved d t V = correction d (failures t V) := by
  rw [unresolved,correction,count_eq]
  by_cases e : badNumber t V = 0
  · have g := (count_flat V b).mp e
    simp [e,Forest.exterior,Comparison.Test.restrict,Comparison.Test.sure,g,sieve_zero]
  rw [exterior_one V (mt (count_flat V b).mpr e)]
  split
  · rfl
  next f => rw [sieve_pos (Nat.pos_of_ne_zero e) (not_lt.mp f)]

end YMCS.Marked.Shell.LocalPhase
end
