import SignedFivePickColour
import SignedFiveDebt
/-! Compare the positive stopping depth and a prescribed number of powers. -/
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


open Torus.Bridge
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

variable {ι : Type} {x : ι → Index} {u₀ : ι → Probe}

variable {q : Mesh 1} {c l : ℝ}

open Torus.Vacuum.Forest
variable {w₀ : ι → Index}

variable {η : ℝ} {S : Finset (Site N)}

lemma colours_pos : 0 < (colours:ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos (α:=ColourCode))

lemma colour_depth (p : 0 < η) (a : δ ≤ η/colours) (z : q.a ≤ δ)
    {m : ℕ} (b : η*beta 1 q.a ≤ m) : colours*blocks δ q ≤ m := by
  have g := q.pos
  have v : 0 < δ := g.trans_le z
  have t : (blocks δ q:ℝ) ≤ 2*δ/q.a := by
    have y : 1 ≤ δ/q.a := (one_le_div g).mpr z
    rw [blocks,Nat.cast_add,Nat.cast_one]
    have e := Nat.floor_le (div_nonneg v.le g.le)
    rw [mul_div_assoc]
    linarith only [y,e]
  have l := (le_div_iff₀ colours_pos).mp a
  have w : (colours:ℝ)*(blocks δ q:ℝ) ≤ m := by
    refine (mul_le_mul_of_nonneg_left t colours_pos.le).trans (le_trans ?_ b)
    rw [beta,mul_one,← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) g.le
  exact_mod_cast w

lemma multi_depth (p : 0 < δ) {K : ℝ} (g : 0 < K) {D : ℕ} (u : K*4/δ ≤ D)
    {m : ℕ} (v : (m:ℝ) ≤ K*beta 1 q.a) : m ≤ blocks δ q * D := by
  have x := (v.trans (linear_credit p g q)).trans (mul_le_mul_of_nonneg_left u
    (Nat.cast_nonneg (blocks δ q)))
  exact_mod_cast x

end YMCS.Marked.Shell.LocalPhase
end
