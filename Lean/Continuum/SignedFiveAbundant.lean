import SignedFiveAnyMany
/-! Full absolute tail with no prescribed locations. -/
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

variable {η K : ℝ}

def Abundant (k : ℤ) (l c η K : ℝ) (j : ℕ) (q : Mesh 1) :=
  ∀ (f : Probe) (t : ℝ), c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
    (∀ U : Field q.sides, f.f (input U) ≠ 0 → η*beta 1 q.a ≤ (violations t U).card) →
    ∀ m : ℕ, (m:ℝ) ≤ K*beta 1 q.a → costOn q k f ≤ (q.a^j)^m

theorem abundant (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (y : 0 < c) (v : 0 < η)
    (g : 0 < K) (j : ℕ) : ∀ᶠ q : Mesh 1 in approach thermalNode L, Abundant k l c η K j q := by
  filter_upwards [crowded k h p y (show 0 < η/4 by positivity) (add_pos v g) (j+4),
    (spacing L).eventually (gt_mem_nhds v),(spacing L).eventually (gt_mem_nhds zero_lt_one),
    site_rate L] with q u z a b f t e h₀ m v₀
  obtain ⟨d,w₀⟩ := cert_size q z.le
  have l₀ : ((blocks η q + m:ℕ):ℝ) ≤ (η+K)*beta 1 q.a := by
    rw [Nat.cast_add,add_mul]
    exact add_le_add w₀ v₀
  refine (certify_bound q k (t:=t) (fun U r => Nat.cast_le.mp (w₀.trans (h₀ U r)))).trans
    (le_trans ?_ (cert_price q a.le b (blocks η q) m j))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun S i => ?_
  have x := (mem_powersetCard.mp i).2
  exact u _ (by rw [x]; exact d) _ _ e (prescribed S t) _ l₀

end YMCS.Marked.Shell.LocalPhase
end
