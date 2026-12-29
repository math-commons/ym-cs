import LoopMarkedCrossRow
import LoopMarkedLogReserve

/-!
# Reading a homogeneous component directly from the joint high and external series
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost
open Slice.BoundMarks (Live Letter)
variable {n : ℕ} {l : ℕ+} {M : Shape} {J : Type} {m H : ℝ}
    (s : Scale l m H) (P : Parameters)
    (p : J → Point (fine l M) 1)
    (A : Fin n → AbsoluteSeries.A (TwoFields.Key l M J))
    (q : Fin n → Site (fine l M)) (σ : ℝ)



open YMCS.Degrees YMCS.Occurrence
def piece (ε : ℝ) (x : J → ℂ) (T : TwoFields.Mixed l M J) (d : ℕ) (X : Modes l M) :=
  ∑' a : Live l M J, if deg (TwoFields.high a.val) = d then
    power (TwoFields.combined ((ε / scaleHigh s) • (fun i => X i.1 i.2)) x) a.val *
      entry a.val T else 0

def pieces (ε : ℝ) (x : J → ℂ) (d : ℕ) (X : Modes l M) :=
  ∑ i, piece s ε x (A i) d X

lemma piece_scale (c : ℝ) (ε : ℝ) (x : J → ℂ) (T : TwoFields.Mixed l M J)
    (d : ℕ) (X : Modes l M) :
    piece s ε x (c • T) d X = (c : ℂ) * piece s ε x T d X := by
  rw [piece,piece,← tsum_mul_left]
  apply tsum_congr
  intro a
  rw [AbsoluteSeries.scale,Complex.real_smul]
  split
  · exact mul_left_comm _ _ _
  rw [mul_zero]

theorem target_piece (T : TwoFields.Mixed l M J) (o : Site (fine l M))
    (x : J → ℂ) (d : ℕ) (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (P.δ/P.t)) :
    grain (letter s p (fun _ : Fin 1 => T) (fun _ => o) σ) P
        ((costed s p (fun _ : Fin 1 => T) (fun _ => o) σ).eval x) d X =
      piece s P.t x T d X := by
  let i : Live l M J → Letter l M J 1 := fun a => (0,a)
  have hi : Function.Injective i := fun _ _ h => congrArg Prod.snd h
  unfold grain
  rw [← hi.tsum_eq]
  · apply tsum_congr
    intro a
    rw [letter_term,BoundMarks.term _ _ _ _ _ X h]
    rfl
  · rintro ⟨j,a⟩ _
    exact ⟨a,Prod.ext (Subsingleton.elim _ _) rfl⟩

theorem distributed_piece [LinearOrder (Free l M)] (hσ : 0 ≤ σ)
    (z : Distributed (letter s p A q σ) P)
    (x : J → ℂ) (hx : ∀ j, ‖x j‖ ≤ 1) (d : ℕ)
    (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (P.δ/P.t)) :
    grain (letter s p A q σ) P ((costed s p A q σ).eval x) d X =
      pieces s A P.t x d X := by
  have k := (High.sample_source_sum (letter s p A q σ) P _
    ((costed s p A q σ).bound hσ x hx) (z.row _ _) univ d X).summable
  simp only [subset_univ,if_true] at k
  unfold grain pieces
  rw [k.tsum_prod,tsum_fintype]
  apply sum_congr rfl
  intro i _
  apply tsum_congr
  intro a
  rw [letter_term,BoundMarks.term _ _ _ _ _ X h]
  rfl

#print axioms piece_scale
#print axioms target_piece
#print axioms distributed_piece
end YMCS.Torus.WilsonLoop.Marked
