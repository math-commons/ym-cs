import CloverShellCoarseTransfer
/-! Construct sparse rectangular approaches with each selected count divisible by the same growing integer. -/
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
variable {M J R : Mesh 1 → ℕ} {h l : ℕ} {z : ℂ}
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

def residueStart (M : Mesh 1 → ℕ) (q : Mesh 1) := toMultiple (M q) (S.len q)

def regularArm (v : SparseScale L M n h) (j : ℕ) :=
  enlarge S (v.near (near_progression (R:=residueStart S M) (fun _ => toMultiple_le _ _) j))

lemma regular_size (v : SparseScale L M n h) (j : ℕ) :
    (regularArm S v j).size = S.size := by simp [regularArm,enlarge,advanceArm]

lemma regular_dvd (v : SparseScale L M n h) (j : ℕ) (q : Mesh 1) :
    M q ∣ (regularArm S v j).len q := by
  rw [regularArm,enlarge_len]
  exact toMultiple_dvd (v.pos q) (S.len q) j

lemma regular_len (v : SparseScale L M n h) (j : ℕ) (q : Mesh 1) :
    (regularArm S v j).len q = S.len q + (residueStart S M q+j*M q) :=
  enlarge_len _ _ _
end Unpaired

end YMCS.Marked.Shell
end
