import FusionSpan

/-!
# Moving a reflected board inside a real box
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Free
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

variable {a b c d : Span}

def free_dim3 (w : Mesh 1) (a b c : Span) := dim (slots c.edge w) (slots a.edge w) (slots b.edge w)

def free_observation (l : ℕ) (P : Plan m) (a b c : Span) (T : Finset Vertex) (w : Mesh 1) :=
  avg w l P.labels (nodes (free_dim3 w a b c) w P) T

lemma free_rotate_obs (l : ℕ) (P : Plan m) (a b c : Span) (T : Finset Vertex) (w : Mesh 1) :
    free_observation l (spin P) b c a (T.image Board.turn) w = free_observation l P a b c T w := by
  have h : free_dim3 w b c a = (free_dim3 w a b c) ∘ cyc := by
    funext j;fin_cases j <;> rfl
  unfold free_observation
  rw [h]
  exact rotate_avg w l P.labels (nodes (free_dim3 w a b c) w P) T

lemma Ready.top (h : Ready P c w) (a b : Span) (j : Fin m) :
    (nodes (free_dim3 w a b c) w P j 2).val = Shell.blocks (P.pos j 2) w := by
  apply ZMod.val_natCast_of_lt
  change _ < (rect (slots a.edge w) (slots b.edge w) (c.edge w) (c.edge w) 2).val
  rw [LengthChange.count]
  have := h j 2
  omega

lemma Ready.margin (h : Ready P c w) (a b : Span) (j : Fin m) :
    LinkRP.margin (c.edge w) 2 (nodes (free_dim3 w a b c) w P j) := by
  unfold LinkRP.margin
  rw [h.top]
  exact h j 2

def FreeCuts (j : Axis) : Prop :=
  ∀ {m : ℕ} {P : Plan m} {a b c : Span} (l : ℕ), Fits P a → Fits P b → Fits P c →
    ∀ᶠ w in BoxControl.fine, ∀ T, ‖free_observation l P a b c T w‖^2 ≤
      ‖free_observation l P a b c (copyFace j false T) w‖ *
      ‖free_observation l P a b c (copyFace j true T) w‖

lemma free_cut_time : FreeCuts 2 := by
  intro m P a b c l _ _ C
  filter_upwards [C.safe] with w g
  intro T
  have z := cs (LengthChange.count (slots a.edge w) (slots b.edge w) (c.edge w) (c.edge w))
    (g.margin a b) (part_front false T) (part_front true T) w l P.labels
  have same (a : Bool) : Board.join (frontPart a T) (frontPart a T) = copyFace 2 a T := by
    ext v; rw [join_parts,ite_self]
  have all : Board.join (frontPart false T) (frontPart true T) = T := by
    ext v; rw [join_parts,copy_mem]; cases v 2 <;> simp
  rw [all,same,same] at z
  exact z

lemma FreeCuts.cycle {j : Axis} (h : FreeCuts j) : FreeCuts (cyc j) := by
  intro m P a b c l A B C
  filter_upwards [h l B.spin_room C.spin_room A.spin_room] with w k
  intro T
  have g := k (T.image Board.turn)
  rwa [← turn_copy,← turn_copy,free_rotate_obs,free_rotate_obs,free_rotate_obs] at g

theorem free_cuts (j : Axis) : FreeCuts j := by
  fin_cases j
  · exact free_cut_time.cycle
  · exact FreeCuts.cycle (FreeCuts.cycle free_cut_time)
  exact free_cut_time

#print axioms free_rotate_obs
#print axioms Ready.top
#print axioms Ready.margin
#print axioms free_cut_time
#print axioms FreeCuts.cycle
#print axioms free_cuts

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Free
