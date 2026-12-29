import SignedFiveTilePoint
/-! The product of passing tests is the exact joint indicator. -/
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

lemma tile_indicator (v : m+1 ≤ radius r) (t : ℝ) (U : Field N) (x : ι → Index)
    (A : Finset ι) :
    (gate (locatedTests N r x (fun _ => tileProbe N (radius r) m v t)) ∅ A).w U =
      if clean r m t x A U then 1 else 0 := by
  simp only [gate,pass,hit,prod_empty,one_mul,Comparison.Test.rest,test_alarm]
  split
  next h =>
    apply prod_eq_one
    intro j b
    rw [if_neg (h j b),sub_zero]
  next h =>
    unfold clean at h
    push Not at h
    obtain ⟨j,b,y⟩ := h
    exact prod_eq_zero b (by rw [if_pos y,sub_self])

def tiled (k : ℤ) (q : Mesh 1) (r m : ℕ) (t : ℝ) (x : ι → Index) (A : Finset ι) :=
  Torus.expectation (beta 1 q.a) k (fun U : Field q.sides => if clean r m t x A U then 1 else 0)

lemma tile_law (k : ℤ) (q : Mesh 1) (v : m+1 ≤ radius r) (t : ℝ)
    (x : ι → Index) (A : Finset ι) :
    cellLaw q k r x (fun _ => tileProbe q.sides (radius r) m v t) ∅ A =
      tiled k q r m t x A := by
  unfold cellLaw sieveLaw tally tiled Torus.expectation
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [tile_indicator]
  split <;> simp

end YMCS.Marked.Shell.LocalPhase
end
