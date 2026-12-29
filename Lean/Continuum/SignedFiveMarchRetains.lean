import SignedFiveMarchInduction
import SignedFiveReturnTest
import SignedFiveAccurateTest
/-! Uniform all-power rejection for complex marked products after every fixed number of steps. -/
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

lemma Equipped.loss (b : Equipped q k C r c w n j)
    (S : Finset (Site q.sides)) (f : Site q.sides → Probe) (u : S.card ≤ n)
    (v : ∀ i ∈ S, block 7 2 (f i)) :
    ‖weigh (beta 1 q.a) k (finalTest C).rest (inserted S f)‖ ≤ q.a^(j+1) := by
  have h := (b S f u v).done
  rw [return_weigh C (start_int q k S f),weigh_split (F:=inserted S f) _ _ _
    (Complex.continuous_ofReal.measurable.comp (prod_meas S f)) (inserted_small S f)] at h
  exact h

theorem march_retains (k : ℤ) (h : L ∈ sizes) (o : ℕ+) (p : 0 < τ) (n d j : ℕ) :
    ∀ᶠ q in approach thermalNode L, ∀ (M : Shape) (C : Channel q.sides M), March o τ q d C →
      Retains k q (finalTest C) n j := by
  obtain ⟨w,z⟩ := march_induction k h o p n d (r:=3) le_rfl
    (show (0:ℝ)<1/4 by norm_num) le_rfl (j+1)
  filter_upwards [z,spare_power L (4^n) j] with q a b M C h₀ x A y
  rw [weigh,weighted_parts _ y]
  refine (norm_sum_le _ _).trans (le_trans ?_ b)
  rw [← blend_norm,sum_mul]
  refine sum_le_sum fun u _ => ?_
  rw [norm_mul,together_value]
  exact mul_le_mul_of_nonneg_left
    ((a _ _ h₀).loss _ _ (anchorSet_le _) (fun i _ =>
      together_local (fun i => mask_local (y i) (u i) 2) i)) (norm_nonneg _)

end YMCS.Marked.Shell.LocalPhase
end
