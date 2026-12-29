import CornerStart
/-!
# Any translated grid meeting the initial budget suffices
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Corner
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox FiveBox.CapSignal
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
open Torus.ShortTrace (Padded)
open Ladder
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

def Ready (B : Schedule) (l j r Q : ℕ) :=
  ∀ S : System B l j, OnGrid r (B.rate l j r S.modes) Q (bound r 0)

lemma expand (v : Ready B l j r Q) (h : Size r Q) (S : System B l j) (D : ℕ) :
    OnGrid r (B.rate l j r S.modes) (2^D*Q) (bound r D) := by
  induction D with
  | zero => simpa using v S
  | succ D ih =>
    have e : Even (2^D*Q) := h.even.mul_left _
    have p : 0 < 2^D*Q := Nat.mul_pos (by positivity) h.pos
    rw [pow_succ',mul_assoc,bound]
    exact double_grid (S.rules r) ih p e (bound_nn r D) (scaled_small r D)

theorem terminal (v : Ready B l j r Q) (h : Size r Q) (D : ℕ) :
    Readout l r (B.square j (2^D*Q)) (scaled r D) := by
  obtain ⟨S⟩ := system B l j
  have b : 2 ≤ widthAt r := by unfold widthAt; omega
  have z := (expand v h S D 2 2 (by decide) b (by decide) b).trans
    (le_mul_of_one_le_left (bound_nn r D) (one_le_pow₀ (axis_lower r) (n:=4)))
  exact B.readout l j r (Nat.mul_pos (by positivity) h.pos)
    (((le_max_left _ _).trans (le_max_left _ _)).trans z)

theorem deep (v : ∃ᶠ j in atTop, Ready B l j r Q) (h : Size r Q)
    (D : ℕ) (e : 0 < ε) :
    AtDepth l r B.R (Q * B.R) (3/4*(3/4)) ε D := by
  rw [AtDepth,show (2:ℝ)^D*(Q*B.R) = ((2^D*Q:ℕ):ℝ)*B.R by push_cast; ring]
  apply (B.approaches (Nat.mul_pos (by positivity) h.pos)).frequently
  exact v.mono fun j w => ⟨scaled r,scaled_chain r D e.le,terminal w h D⟩

theorem grid_suffices (o : 0 < r) (h : Size r Q) (v : ∃ᶠ j in atTop, Ready B l j r Q) :
    ThermalBound.Scalar l r := by
  obtain ⟨D,δ,e,g⟩ := finite_level o (p:=3/4) (q:=3/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (g l B.R _ B.pos (mul_pos (Nat.cast_pos.mpr h.pos) B.pos) (deep v h D e)).1

#print axioms expand
#print axioms terminal
#print axioms deep
#print axioms grid_suffices
end YMCS.Marked.FiniteLevel.Corner
