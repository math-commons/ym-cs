import JointSquare
/-!
# The continuation uses only the local exterior bound and a trace
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Collective
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

variable {S : ℝ}
open Recenter Arc
def Source (F : Box) (r : ℕ) (R : ℝ) :=
  ∀ ⦃x y⦄, near r x → near r y → |atSquare F r 1 x y| ≤ exp (-Recenter.total r R)

theorem rectangle (a : Short F r t) (p : 4*degree r ≤ R)
    (k : Source F r R)
    (i : 1 ≤ x) (j : x ≤ R) (u : 1 ≤ y) (v : y ≤ 4) :
    |atSquare F r 1 x y| ≤ exp (-need r R) := by
  have g : 4 ≤ R := by linarith [degree_one r]
  have h : (1:ℝ)/2 ≤ 1 := by norm_num
  have w : radius r ≤ 4*R := by unfold radius; linarith [degree_one r]
  have s := nested (four r) w
  have d := nested (four r) (show radius r ≤ 16*degree r by unfold radius; linarith [degree_one r])
  refine transfer (by norm_num) (space r) (need_nn r g)
    ((a.second i).lift (by norm_num) h r) ?_ u (by linarith)
  intro y q z
  refine Arc.read (x:=x) (f:=fun z => atSquare F r 1 z y) (by linarith : 4 ≤ 4*R)
    (cross_nn r g) ((a.first q).lift (by linarith) h r) ?_ i (by linarith)
  intro x f m
  exact k ⟨f,by linarith only [s,m]⟩ ⟨q,by linarith only [d,z]⟩

lemma strip (a : Short F r t) (p : 4*degree r ≤ R)
    (k : Source F r R) (i : 1 ≤ x) (j : x ≤ R) :
    Strip F r x (precision r R) := by
  intro y u v
  rw [← paid_score]
  exact recover_score ((paid_trace a.trace r).lists (one_pos.trans_le i)
    (one_pos.trans_le u)).choose_spec (lower a.trace r i j u v)
      (rectangle a p k i j u v)

theorem links (a : Short F r t) (p : 4*degree r ≤ R)
    (k : Source F r R) :
    Bridge.Chain (F 1 1 1) (F 1 1 R) (F 1 R R) (F R R R) R (Bridge.ceiling r) := by
  have g : 4 ≤ R := by linarith [degree_one r]
  have i : 1 ≤ R := by linarith
  exact telescope a.trace g (strip a p k le_rfl i) (strip a p k i le_rfl)

#print axioms rectangle
#print axioms strip
#print axioms links
end YMCS.Marked.FiniteLevel.ThinDisk.Collective
