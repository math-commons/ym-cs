import SignedFiveStrongTail
import SignedFiveTailSizes
/-! Arbitrarily high powers per lattice unit on paid large sets, with no alignment hypothesis. -/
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

def Crowded (k : ℤ) (l c η K : ℝ) (j : ℕ) (q : Mesh 1) :=
  ∀ (S : Finset (Site q.sides)), η*beta 1 q.a ≤ S.card →
    ∀ (f : Probe) (t : ℝ), c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
      forcesAt S f t → ∀ m : ℕ, (m:ℝ) ≤ K*beta 1 q.a → costOn q k f ≤ (q.a^j)^m

theorem crowded (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (y : 0 < c) (v : 0 < η)
    {K : ℝ} (g : 0 < K) (j : ℕ) : ∀ᶠ q : Mesh 1 in approach thermalNode L, Crowded k l c η K j q := by
  obtain ⟨δ,z,a,u⟩ := full_price k h p y _ (div_pos v colours_pos)
  obtain ⟨D,b⟩ := exists_nat_gt (K*4/δ)
  filter_upwards [u (j*D),(spacing L).eventually (gt_mem_nhds z),
    (spacing L).eventually (gt_mem_nhds zero_lt_one)] with q e o x S l₀ f t w h₀ m r₀
  have c₀ := colour_depth v a o.le l₀
  have s := multi_depth z g b.le r₀
  have p₀ := e _ (blocks_pos δ q) rfl S c₀ f t w h₀
  rw [pow_mul q.a j D,← pow_mul (q.a^j),Nat.mul_comm D] at p₀
  exact p₀.trans (pow_le_pow_of_le_one (pow_pos q.pos _).le (pow_le_one₀ q.pos.le x.le) s)

end YMCS.Marked.Shell.LocalPhase
end
