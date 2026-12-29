import SignedFiveConditionalLaw
/-! The estimates hold along every rectangular physical approach whenever the block shape aligns. -/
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
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

variable {M : Shape} {o : ℕ+} {τ ρ : ℝ}
variable {X : Site M → Site N} {D H : Finset (Site M)} {B₀ : Site M → Probe}

variable {Y : Site M → Comparison.Test M} {W : Field M} {z : Site M}
open Torus.Vacuum.Colour

lemma arbitrary_tall (h : L ∈ sizes) (n : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ d, n ≤ (q.sides d).val := by
  have v : Tendsto thermalNode (approach (thermalNode (R:=1)) L) (𝓝 (0,L)) := tendsto_comap
  exact eventually_tall (r:=id) v.fst_nhds h v.snd_nhds n

theorem sound_grid (k : ℤ) (h : L ∈ sizes) (o : ℕ+) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ M, q.sides = Cells.fine o M → Sound k q o j M := by
  have a : 0 < patchFraction o := div_pos (portion_pos _) (divisor_pos _)
  have b : 0 < spanFine o := Nat.succ_pos _
  have t := patch_ready k h (show 0 < (o.val:ℝ) by positivity) a (show 0 < patchWidth o
    from Nat.succ_pos _) b j
  filter_upwards [t,arbitrary_tall h (spanFine o+1),(spacing L).eventually
    (gt_mem_nhds zero_lt_one),(cool_limit (L:=L) o).eventually
      (eventually_gt_atTop 1)] with q p e z d M l₀
  refine ⟨by rw [← l₀]; exact e,?_,by rw [← l₀]; exact p.response_estimates z.le⟩
  exact div_pos (pow_pos (Real.log_pos d) _) (zero_lt_one.trans d)

end YMCS.Marked.Shell.LocalPhase
end
