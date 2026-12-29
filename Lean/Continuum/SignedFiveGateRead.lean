import SignedFiveGate
/-! Normalize every term of the finite expansion by the same signed partition function. -/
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

open MarkFlow
variable {J : Laws N} {X : Comparison.Test N}
open Torus.Vacuum.Forest Torus.Vacuum.Forest.WilsonBall

variable {X₀ : ι → Comparison.Test N} {T : Field N → ℂ} {Z₀ : ℂ}

def locatedTests (N : Shape) (r : ℕ) (x : ι → Index) (u : ι → Probe) :=
  fun j => query N (slotted (radius r) (x j) (u j))

lemma hit_eq (N : Shape) (r : ℕ) (x : ι → Index) (u : ι → Probe) (A : Finset ι) :
    hit (locatedTests N r x u) A = query N (cluster (radius r) x u A) := rfl

def cellLaw (q : Mesh 1) (k : ℤ) (r : ℕ) (x : ι → Index) (u : ι → Probe) :=
  sieveLaw (density (beta 1 q.a) k) (Z q.sides (beta 1 q.a) k)
    (locatedTests q.sides r x u)

theorem cell_free (q : Mesh 1) (k : ℤ) (r : ℕ) (x : ι → Index) (u : ι → Probe) (A : Finset ι) :
    ‖cellLaw q k r x u A ∅‖ =
      readout (beta 1 q.a) k q.sides (cluster (radius r) x u A) := by
  have g (U : Field q.sides) : (gate (locatedTests q.sides r x u) A ∅).w U =
      (cluster (radius r) x u A).f (input U) := by
    simp only [gate,pass,hit,prod_empty,mul_one]
    rfl
  simp only [cellLaw,sieveLaw,tally,g,Complex.real_smul,readout,Torus.expectation]
  simp only [mul_comm]

theorem cell_start (q : Mesh 1) (k : ℤ) (r : ℕ) (x : ι → Index) (u : ι → Probe) :
    cellLaw q k r x u ∅ ∅ = 1 := by
  simp only [cellLaw,sieveLaw,tally,gate,pass,hit,prod_empty,mul_one,one_smul]
  exact div_self (grid_nz k q)

end YMCS.Marked.Shell.LocalPhase
end
