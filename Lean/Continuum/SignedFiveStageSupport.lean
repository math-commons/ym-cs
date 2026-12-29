import SignedFiveStageScale
/-! The final volume is supported inside its own core radius. -/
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

lemma March.support (h : March o τ q (d+1) C) (F : Field q.sides → ℂ) (V : Field M)
    (e : C.send F V ≠ 0) : flat (MarkFlow.radius (stageB o q (d+1))) V := by
  cases h with
  | next g p =>
    by_contra b
    have u (U : Field (Cells.fine o M)) :
        (coreCut o M (stageB o q (d+1))).accept U V = 0 := by
      by_contra a
      exact b ((Forest.core_iff _ U V).mp a).2.1
    apply e
    simp only [Channel.send,Channel.pass,if_true,Cut.applyK,Cut.K,u,mul_zero,zero_smul,
      integral_zero]

lemma March.capture (h : March o τ q d C) (a : 0 < d) (b : MarkFlow.radius (stageB o q d) ≤ t)
    (F : Field q.sides → ℂ) :
    MarkFlow.capture C t F = ∫ V, C.send F V ∂prior M := by
  cases d with
  | zero => omega
  | succ d =>
    rw [MarkFlow.capture,← integral_indicator (Laws.visible M t)]
    refine integral_congr_ae (.of_forall fun V => ?_)
    by_cases e : C.send F V = 0
    · simp [Set.indicator,e]
    have y : V ∈ Laws.flatSet M t :=
      fun x i j => (h.support F V e x i j).trans b
    exact Set.indicator_of_mem y _

lemma March.extent (h : March o τ q d C) (i : Axis) :
    stageSpacing o q d * (M i).val = lengths q i := by
  rw [lengths,h.shape]
  simp only [Cells.fine,PNat.mul_coe,Nat.cast_mul,stageSpacing,mul_assoc]
  simp

end YMCS.Marked.Shell.LocalPhase
end
