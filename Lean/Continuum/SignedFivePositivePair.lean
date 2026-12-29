import SignedFiveCellPower
import CloverShellFailRatePhase
import CloverShellFailRateReady
/-! Only the pure positive probability needs to be small for the last term in the expansion. -/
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

open MarkFlow
variable {J : Laws N} {X : Comparison.Test N}

lemma pure_control (p : J.positive) (b : J.good) (g : 0 ≤ t) (u : X.pure J ≤ t^2*J.zE) :
    eventCost X J.a ≤ t*J.reference := by
  have v := event_pair X b
  have z := v.bound
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs] at z
  have y : X.doubled J ≤ J.zP := integral_mono (X.weight J.ip) J.ip
    (fun U => mul_le_of_le_one_right (b U).right (X.hi U))
  apply le_of_sq_le_sq _ (mul_nonneg g (Laws.reference_pos p).le)
  rw [mul_pow,Laws.reference,sq_sqrt (mul_pos p.1 p.2).le,← mul_assoc]
  exact z.trans (mul_le_mul u y v.right (mul_nonneg (sq_nonneg _) p.1.le))

lemma big_odd (v : ℝ) : ∃ l : ℕ+, Odd l.val ∧ 32 ≤ l.val ∧ v < l.val := by
  obtain ⟨n,h⟩ := exists_nat_gt (max v 32)
  have b : 32 < n := by exact_mod_cast (max_lt_iff.mp h).2
  exact ⟨⟨2*n+1,by omega⟩,⟨n,rfl⟩,by change 32 ≤ 2*n+1; omega,
    ((max_lt_iff.mp h).1).trans_le (by exact_mod_cast (show n ≤ 2*n+1 by omega))⟩

theorem log_cost (k : ℤ) (h : L ∈ sizes) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L, logPrice q k ≤ C*beta 1 q.a := by
  obtain ⟨v,y⟩ := signed_regime (show (0:ℝ) < 1 by norm_num)
  obtain ⟨l,o,a,t⟩ := big_odd v
  obtain ⟨z,_,_,_,_,_,_,g⟩ := y l o a t k
  let x := 15*z.setup.transport * boxRatio L
  have u : x < |x|+1 := (le_abs_self _).trans_lt (lt_add_one _)
  exact ⟨|x|+1,by positivity,g.phase h (Q:=id) tendsto_id u⟩

end YMCS.Marked.Shell.LocalPhase
end
