import SignedFiveOpBound
/-! An exact stack of unequal marked slabs and arbitrary empty intervals. -/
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

variable {P : Mesh 1 → Prop} {K : ℝ}

variable {α : Type} [Fintype α] {w : ℕ} {u : α → Index}

open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

inductive Stitched (k : ℤ) (q : Mesh 1) (j : ℕ) : ℕ → Probe → ℕ → ℕ → Prop
  | paid {r : ℕ} {f : Probe} (e : block r 2 f) (w : Billed k q j r f) : Stitched k q j r f (r+1) 0
  | clear (r : ℕ) : Stitched k q j r .empty 0 (r+1)
  | glue {r s : ℕ} {f g : Probe} {m n a b : ℕ} (u : Stitched k q j r f m a) (v : Stitched k q j s g n b) :
      Stitched k q j (r+1+s) (follow r f g) (m+n) (a+b)

lemma Stitched.total (p : Stitched k q j r f m d) : r+1 = m+d := by
  induction p <;> omega

lemma Stitched.locality (p : Stitched k q j r f m d) : block r 2 f := by
  induction p with
  | paid u _ => exact u
  | clear => exact fun _ _ _ => rfl
  | glue _ _ u v => exact follow_block u v

lemma Reserved.enlarge {I : Type} [Fintype I] [DecidableEq I] {T A : Mat I}
    {Z : Cut.Frame T} {h g : ℝ} (p : Reserved Z A h m) (a : h ≤ g) :
    Reserved Z A g m := by
  refine ⟨p.1.trans a,fun U V t => (p.2 U V t).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right a (norm_nonneg _)) (norm_nonneg _)) (section_nn _ _ _)

end YMCS.Marked.Shell.LocalPhase
end
