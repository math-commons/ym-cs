import CornerGrid
/-!
# An explicit cubic bound on the largest required aspect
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

def power (r : ℕ) := Nat.clog 2 (128*(r+1))
def scale (r : ℕ) := (2^power r : ℕ)*(2^power r)
def aspect (r : ℕ) := widthAt r * scale r

lemma power_pos (r : ℕ) : 0 < power r := Nat.clog_pos (by decide) (by omega)

lemma sized (r : ℕ) : Size r (scale r) := by
  have z : Even (2^power r : ℕ) := by
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (power_pos r).ne'
    rw [e,pow_succ']
    exact even_two_mul _
  exact ⟨z.mul_right _,_,rfl,Nat.le_pow_clog (by decide) _⟩

theorem cubic (r : ℕ) : aspect r ≤ 2^20 * (r+1)^3 := by
  have g : 2^power r ≤ 256*(r+1) := by
    have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2)
      (show 1 < 128*(r+1) by omega)
    change 2^(power r).pred < _ at h
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (power_pos r).ne'
    rw [e,Nat.pred_succ] at h
    rw [e,pow_succ]
    omega
  have p := Nat.mul_le_mul_left (widthAt r) (Nat.mul_le_mul g g)
  exact p.trans_eq (by unfold widthAt; ring)

theorem sufficient (o : 0 < r) (p : aspect r ≤ L)
    (g : ∃ᶠ j in atTop, Three (B.logs l j) L (r+1/4)) :
    ThermalBound.Scalar l r :=
  grid_suffices o (sized r) (g.mono fun _ w => fun S => w.start (sized r) p o S)

#print axioms sized
#print axioms cubic
#print axioms sufficient
end YMCS.Marked.FiniteLevel.Corner
