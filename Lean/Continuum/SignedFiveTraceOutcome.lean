import SignedFiveTerminalTV
/-! Pull the entire measurement back through the unrestricted Markov kernel. -/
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


open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

variable {H : Comparison.Test N} {Y : Site N → Comparison.Test N}
variable {E : Finset (Site N)} {B : ℝ}

variable {A : Site M → Comparison.Test M} {D : Finset (Site M)}
variable {g : Comparison.Test M} {i : Site M}

open MarkFlow
variable {q : Mesh 1} {s K c τ : ℝ} {j n w : ℕ}
variable {T : Field (Cells.fine o M) → ℂ} {z₀ : ℂ} {P : Cut o M}

open Torus.Bridge
variable {f : Site N → Probe} {S : Finset (Site N)}

variable {C : Channel q.sides M}

variable {cap : Mesh 1 → ℕ} {θ : ℝ}

variable {F₀ G₀ : Field (Cells.fine o M) → ℂ}
variable {J : Comparison.Test N} {g₀ : Comparison.Test M}

variable {P₁ P₂ : Field M → ℂ}

variable {ι : Type} [Fintype ι] {Z₁ : ι → Comparison.Test N} {Z₂ : ι → Comparison.Test M}

lemma Sensitive.pulled_at (l : Sensitive i R g) (o : ℕ+) (p : 0 ≤ s) :
    Sensitive (Cells.start o i) (distanceIn o R) (pulled o p g) := by
  intro U V e
  rw [shifted_kernel,shifted_kernel]
  refine integral_congr_ae (.of_forall fun W => ?_)
  exact congrArg (_ * ·) (l _ _ (e.forecast W))

lemma Outcomes.pull_family (l : Outcomes i R Z₂) (o : ℕ+) (p : 0 ≤ s) :
    Outcomes (Cells.start o i) (distanceIn o R) (fun j => pulled o p (Z₂ j)) := by
  refine ⟨fun j => (l.loc j).pulled_at _ _,fun U => ?_⟩
  simp only [pulled,Comparison.Test.back]
  rw [← integral_finsetSum _ (fun j _ => Comparison.Test.joint_int _ _ p U)]
  simp only [Comparison.Test.joint,← mul_sum,l.total,mul_one,Cut.K,Cut.whole,kernel_mass]

def pulledRadius (o : ℕ+) : ℕ → ℕ → ℕ
  | 0, r => r
  | d+1, r => pulledRadius o d (distanceIn o r)

theorem March.pull_outcomes (h : March o τ q d C) (l : Outcomes i R Z₂) (k : ℤ) :
    ∃ (x : Site q.sides) (Z₁ : ι → Comparison.Test q.sides),
      Outcomes x (pulledRadius o d R) Z₁ ∧
      ∀ j, unrestricted q k C (Z₂ j) = inspect (bareInput q k) (Z₁ j) := by
  induction h generalizing R with
  | start => exact ⟨i,Z₂,l,fun _ => rfl⟩
  | @next d M C h p ih =>
    obtain ⟨x,Z,a,b⟩ := ih (l.pull_family o p)
    refine ⟨x,Z,a,fun j => ?_⟩
    rw [← b]
    exact Comparison.Test.adjoint (Cut.whole o M) (Z₂ j) p (h.unmarked k 0 0).integrable.1

end YMCS.Marked.Shell.LocalPhase
end
