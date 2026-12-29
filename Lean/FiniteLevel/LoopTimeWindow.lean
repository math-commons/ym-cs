import LoopTimeThinSlab
/-!
# Smeared Wilson packets and limits of their lattice matrix elements
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

open Transfer
variable {I : Type} {f : Filter I} [CompleteSpace E]

def crossing (x y : History) (p : List ℕ) (d : ℝ≥0) (t : ℝ) : Tape ℝ :=
  reverse x.word ++ ((p.map fun i => (t,i)) ++ move (d:ℝ) y.word)

lemma crossing_schedule (x y : History) (p : List ℕ) (d : ℝ≥0) :
    Grid.ScheduleMeasurable (crossing x y p d) := by
  apply (Grid.schedule_const _).append
  apply Grid.ScheduleMeasurable.append _ (Grid.schedule_const _)
  induction p with
  | nil => exact Grid.schedule_const []
  | cons i p ih => exact ih.cons measurable_id i

lemma packet_front (p : List ℕ) (x : History) (t : ℝ) :
    move t (packet p x).word = (p.map fun i => (t,i)) ++ move t x.word := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    change (0+t,i)::move t (packet p x).word = (t,i)::_
    rw [zero_add,ih]
    rfl

namespace Model
variable (A : Model S E)

lemma mark_commutes (i : ℕ) (p : List ℕ) : Commute (A.M i) (A.block p) := by
  induction p with
  | nil => exact Commute.one_right _
  | cons j _ ih => exact (A.commute i j).mul_right ih

theorem block_symmetric (p : List ℕ) : IsSelfAdjoint (A.block p) := by
  induction p with
  | nil => exact star_one _
  | cons i p ih =>
    change star (A.M i * A.block p) = _
    rw [star_mul,show star (A.M i) = A.M i from A.adjoint i,
      show star (A.block p) = A.block p from ih,← (A.mark_commutes i p).eq]
    rfl

lemma crossing_entry (x y : History) (p : List ℕ) (d : ℝ≥0) {t : ℝ} (q : t ∈ Set.Ioo 0 (d:ℝ)) :
    ⟪A.state x,place A.flow (A.block p) d t (A.state y)⟫_ℂ = S (crossing x y p d t) := by
  rw [place_apply,A.shift,A.block_action,A.shift,A.basis.inner,overlap]
  simp only [later,packet_front,move_move,Real.coe_toNNReal _ q.1.le,
    Real.coe_toNNReal _ (sub_nonneg.mpr q.2.le),sub_add_cancel]
  rfl

def window (p : List ℕ) (d : ℝ≥0) := slabMean A.flow (A.block p) d

theorem window_symmetric (p : List ℕ) (d : ℝ≥0) : IsSelfAdjoint (A.window p d) :=
  slab_mean_symmetric A.flow _ d (A.block_symmetric p)

theorem window_short (p : List ℕ) (d : ℝ≥0) : ‖A.window p d‖ ≤ 1 :=
  (slab_mean_short _ _ _).trans (A.block_unit p)

theorem window_limit (p : List ℕ) (x : E) :
    Tendsto (fun d => A.window p d x) (𝓝[>] 0)
      (𝓝 (A.compressed p (project A.flow x):E)) :=
  slab_mean_limit A.flow (A.block p) x

theorem window_vacuum (p : List ℕ) (d : ℝ≥0) :
    A.window p d A.vacuum = (average A.flow d (A.state (packet p empty)):E) := by
  rw [window,slab_mean_vacuum _ _ _ A.fixed,vacuum,A.block_action]

theorem slab_lattice [f.IsCountablyGenerated] (R : Grid.Readings f S)
    (x y : History) (p : List ℕ) (d : ℝ≥0) {w : ℝ → ℂ} (h : IntegrableOn w (Set.Ioo 0 (d:ℝ))) :
    Tendsto (fun j => ∫ t in Set.Ioo 0 (d:ℝ), w t * R.readAt j (crossing x y p d t)) f
      (𝓝 (⟪A.state x,slab A.flow (A.block p) d w (A.state y)⟫_ℂ)) := by
  rw [slab_inner _ _ _ h]
  have e : (∫ t in Set.Ioo 0 (d:ℝ), w t *
      ⟪A.state x,place A.flow (A.block p) d t (A.state y)⟫_ℂ) =
      ∫ t in Set.Ioo 0 (d:ℝ), w t * S (crossing x y p d t) :=
    setIntegral_congr_fun measurableSet_Ioo fun t q =>
      congrArg (w t * ·) (A.crossing_entry x y p d q)
  rw [e]
  exact (R.smears (crossing_schedule x y p d)).weighted h

end Model

#print axioms crossing_schedule
#print axioms packet_front
#print axioms Model.mark_commutes
#print axioms Model.block_symmetric
#print axioms Model.crossing_entry
#print axioms Model.window_symmetric
#print axioms Model.window_short
#print axioms Model.window_limit
#print axioms Model.window_vacuum
#print axioms Model.slab_lattice

end YMCS.Torus.WilsonLoop.Time
