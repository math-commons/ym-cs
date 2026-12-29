import CloverShellBlockGridRecover
/-! The full fixed-torus target with exact powers of the blocking base in all three directions. -/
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
variable {X : Samples n} {Q : ι → Observation 1 n} {J : ι → ℕ} {θ : ℝ} {l : ℕ} {z : ℂ}
variable {w : ℝ → ℕ}

theorem stride_criterion (k : ℤ) (c : Covers w) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g k R ↔
      SparseEstimate k.natAbs (bySpacing w) ∧ OnStride w k.natAbs univ := by
  obtain ⟨h,v⟩ := c 3
  rw [reduced_abs k hg hR,sparse_iff _ (j:=h) (fun L _ => v L),stride_all _ c]

def blockPower (b : ℕ) (θ a : ℝ) := b ^ Nat.log b (max 1 ⌊a ^ (-θ)⌋₊)

theorem fixed_powers (k : ℤ) (u : 1 < b) (a : 0 ≤ θ) (c : θ < 1)
    (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g k R ↔
      SparseEstimate k.natAbs (radixStep b θ) ∧ OnStride (blockPower b θ) k.natAbs univ :=
  stride_criterion (w:=blockPower b θ) k (radix_scale u a c) hg hR

lemma split_block {l m : ℕ} {s : ℕ} {q : Mesh 1}
    (h : radixStep (l*m) θ q ∣ s) :
    l ^ gridDepth (l*m) θ q ∣ s ∧ m ^ gridDepth (l*m) θ q ∣ s := by
  rw [radixStep,mul_pow] at h
  exact ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩
end Unpaired

end YMCS.Marked.Shell
end
