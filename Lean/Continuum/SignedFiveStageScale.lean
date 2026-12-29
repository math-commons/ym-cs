import SignedFiveRouteRatio
import CloverShellInteriorSmall
/-! Even the last step stays at a vanishing physical spacing. -/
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

def stageSpacing (o : ℕ+) (q : Mesh 1) (d : ℕ) := q.a * (o.val^d : ℕ)

lemma stage_pos (o : ℕ+) (q : Mesh 1) (d : ℕ) : 0 < stageSpacing o q d :=
  mul_pos q.pos (by exact_mod_cast pow_pos o.pos d)

lemma stage_scale (o : ℕ+) (q : Mesh 1) (d : ℕ) :
    stageB o q d = 4 / stageSpacing o q d := by
  simp [stageB,cooling,beta,div_div,stageSpacing]

lemma stage_finer (o : ℕ+) (q : Mesh 1) (a : d ≤ n) : stageSpacing o q d ≤ stageSpacing o q n :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.pow_le_pow_right o.pos a)) q.pos.le

def FineCap (o : ℕ+) (cap : Mesh 1 → ℕ) :=
  ∀ L : Period, Tendsto (fun q => stageSpacing o q (cap q)) (approach thermalNode L) (𝓝 0)

lemma natural_cap (a : 1 < o.val) (v : 0 ≤ θ) (b : θ < 1) :
    FineCap o (gridDepth o.val θ) := fun L => (radix_small a v b L).2

lemma unit_cap (cap : Mesh 1 → ℕ) : FineCap 1 cap := by
  intro L
  simpa [stageSpacing] using spacing L

lemma FineCap.limit (a : FineCap o cap) (τ : ℝ) (L : Period) :
    Tendsto (fun q => stageSpacing o q (actualDepth o τ cap q)) (approach thermalNode L) (𝓝 0) :=
  squeeze_zero (fun q => (stage_pos o q _).le)
    (fun q => stage_finer o q ((actual_le _ _ _ _).trans (pace_le _ _ _ _))) (a L)

lemma FineCap.high (a : FineCap o cap) (τ : ℝ) (L : Period) :
    Tendsto (fun q => stageB o q (actualDepth o τ cap q)) (approach thermalNode L) atTop := by
  refine tendsto_atTop.2 fun K => ?_
  have h := (a.limit τ L).const_mul K
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ)<4 by norm_num))] with q g
  rw [stage_scale,le_div_iff₀ (stage_pos _ _ _)]
  exact g.le

end YMCS.Marked.Shell.LocalPhase
end
