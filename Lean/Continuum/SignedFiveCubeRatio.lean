import SignedFiveCubeLimits
/-! An exact two-cube criterion involving only signed masses in the selected histories. -/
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

open Torus.ObservationGrid
variable {q : Mesh 1} {R : Selection} {o : ℕ+} {θ τ s t x y : ℝ} {P : Period → ℝ}

open Five.Exterior
variable {u v : ℝ}
def cubeTest (k : ℤ) (o : ℕ+) (p : 0 < τ) (θ s u : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ d in atTop,
    let Z := fiveModulus k (activeRoute o p o.val θ) (testGrid o θ s d)
    Z 1 1 1 ^ 8 ≤ Real.exp (u+ε) * Z 2 2 2

lemma Reliable.cube_event (a : Reliable k R) (h : 0 < s) :
    ∀ᶠ q in Five.base 1 s, ∀ u : ℝ,
      (fiveModulus k R q 1 1 1 ^ 8 ≤ Real.exp u * fiveModulus k R q 2 2 2 ↔
        cubeCost (fiveAccepted k R q) ≤ u) := by
  filter_upwards [a.five_exp h Five.pt111,a.five_exp h Five.pt222] with q i j
  intro u
  rw [← i,← j,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,cubeCost]
  push_cast
  constructor <;> intro e <;> linarith

theorem cube_iff (p : 0 < τ) (h : 0 < s) (c : Candidate 1 k P)
    (w : 1 < o.val) (t₀ : 0 < θ) (b₀ : θ < 1) (u : ℝ) :
    cubeTest k o p θ s u ↔ cubeCost (Five.box P s) ≤ u := by
  have a : Reliable k (activeRoute o p o.val θ) :=
    reliable_route o p (measured_grows o p (grid_unlimited w t₀)) k
  have z := rung_grid_limit w t₀.le b₀ (cell_live h h h)
  have l := (a.cube_limits h c).comp z
  have g := z.eventually (a.cube_event h)
  constructor
  · intro f
    apply le_of_forall_pos_le_add
    intro ε pε
    exact le_of_tendsto_of_frequently l (((f ε pε).and_eventually g).mono
      fun _ m => (m.2 _).mp m.1)
  intro e ε pε
  apply Eventually.frequently
  filter_upwards [g,l.eventually (gt_mem_nhds (e.trans_lt (lt_add_of_pos_right _ pε)))] with d i j
  exact (i _).mpr (le_of_lt j)

end YMCS.Marked.Shell.LocalPhase
end
