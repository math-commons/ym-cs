import SignedFiveMirror
/-! Average the difference between two transported readings under common noise. -/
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

lemma pair_gap (P : Cut o M) (a : 0 ≤ s) (g g₀ : Comparison.Test M)
    (f : Integrable F₀ (prior _)) (h : Integrable G₀ (prior _)) :
    inspect ((Cut.whole o M).applyK s F₀) g₀ - inspect (P.applyK s G₀) g =
      ∫ V, (weightAt o s V:ℂ) * (inspect F₀ (lock (Cut.whole o M) g₀ (noise o V)) -
        inspect G₀ (lock P g (noise o V))) ∂prior M := by
  rw [inspect_apply _ a _ f,inspect_apply _ a _ h,
    ← integral_sub (locked_int _ a _ f) (locked_int _ a _ h)]
  simp only [mul_sub]

theorem average_pair (P : Cut o M) (a : 0 ≤ s) (g g₀ : Comparison.Test M)
    (f : Integrable F₀ (prior _)) (h : Integrable G₀ (prior _)) (b : 0 ≤ K) (u : 0 ≤ c)
    (e : K*noiseCost M s ρ ≤ 1)
    (d : ∀ W, ‖inspect F₀ (lock (Cut.whole o M) g₀ W) - inspect G₀ (lock P g W)‖ ≤
      c*premium K s ρ W) :
    ‖inspect ((Cut.whole o M).applyK s F₀) g₀ - inspect (P.applyK s G₀) g‖ ≤ c * Real.exp 1 := by
  rw [pair_gap P a g g₀ f h]
  have v := mul_le_mul_of_nonneg_left (paid_limit o M b e) u
  rw [← integral_const_mul] at v
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ v)
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    ((paid_int _ _ _ _ _).const_mul _) (.of_forall fun V => ?_)
  change ‖(weightAt o s V:ℂ) * (inspect F₀ (lock (Cut.whole o M) g₀ (noise o V)) -
    inspect G₀ (lock P g (noise o V)))‖ ≤ c * paidNoise o K s ρ V
  rw [paidNoise,norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_nn _ _ _),
    mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (d _) (weight_nn _ _ _)

end YMCS.Marked.Shell.LocalPhase
end
