import SignedFiveSteady
/-! The same estimates hold for every integral comparison length between half and all the time period. -/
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

variable {P : Mesh 1 → Prop} {K : ℝ}

def FitTime (q : Mesh 1) (s : ℕ) := (q.sides 2).val ≤ 2*s ∧ s ≤ (q.sides 2).val

lemma middle (h : L ∈ sizes) : ∀ᶠ q : Mesh 1 in approach thermalNode L,
    ∀ d, L d / 2 < lengths q d ∧ lengths q d < 2*L d := by
  refine eventually_all.mpr fun d => ?_
  exact ((physicalArm h d).reaches.eventually (lt_mem_nhds (half_lt_self (h d)))).and
    ((physicalArm h d).reaches.eventually (gt_mem_nhds (by change L d < 2*L d; linarith [h d])))

theorem steady_time (h : L ∈ sizes)
    (v : ∀ X, X ∈ sizes → ∀ᶠ q : Mesh 1 in approach thermalNode X, P q) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ s (p : 2 ≤ s), FitTime q s → P (adjusted q s p) := by
  filter_upwards [(spacing L).eventually (steady h v),middle h] with q a b s p f
  apply a (adjusted q s p) rfl
  constructor
  · intro d
    rw [adjusted_lengths]
    split
    next e =>
      subst d
      have u : ((q.sides 2).val:ℝ) ≤ 2*s := by exact_mod_cast f.1
      have l := mul_le_mul_of_nonneg_left u q.pos.le
      have y : L 2/2 < q.a*(q.sides 2).val := (b 2).1
      linarith
    linarith [(b d).1,h d]
  intro d
  rw [adjusted_lengths]
  split
  next e =>
    subst d
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr f.2) q.pos.le).trans (b 2).2.le
  exact (b d).2.le

end YMCS.Marked.Shell.LocalPhase
end
