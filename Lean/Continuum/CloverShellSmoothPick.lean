import CloverShellSmoothTravel
import CloverShellOpPieces
/-! The same exponential height bound controls each translated clover band and the identity option. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {w l h : ℕ} {ρ X Y : ℝ}
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {T A : Mat I}
open Torus.Bridge
variable {a₀ : Index}

theorem charged_pick (g : 0 ≤ β) (t : 0 < i) (q : stripCap β l i m b B)
    (u : 0 ≤ B) (h : a₀ 2 = 0) (p : Label) (x : Choices β) :
    Charged β l m b i B 7 (carried a₀ (pick β p x)) 1 (heightAt x) := by
  rcases x with (j|j)|c
  · refine charged_of_read g l m b t (carry_block (band_block β p 1 j 2) (by simp [h])) ?_
    rw [carry_expand h,readout_carried,heightAt,Nat.cast_one,one_mul]
    exact q p 1 (by norm_num) j
  · refine charged_of_read g l m b t (carry_block (band_block β p (-1) j 2) (by simp [h])) ?_
    rw [carry_expand h,readout_carried,heightAt,Nat.cast_one,one_mul]
    exact q p (-1) (by norm_num) j
  have a : carried a₀ (pick β p (.inr c)) = .empty := by
    apply same
    intro U
    rfl
  rw [a,heightAt,Charged]
  refine Eventually.of_forall fun j H V v => ?_
  rw [Nat.cast_one,one_mul,zero_div,sub_zero]
  refine (charged_empty g l m b t v 7).trans ?_
  exact le_mul_of_one_le_left (pow_nonneg (normalizer_pos _ _).le _) (Real.one_le_exp u)
end Unpaired

end YMCS.Marked.Shell
end
