import SignedFivePlain
/-! Uniform cancellation of the absolute cost on shortened comparison boxes. -/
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
variable {ι : Type} {S A B : Finset ι} {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

open MarkFlow Real
variable {D : ℝ}

def Affordable (k : ℤ) (q : Mesh 1) :=
  ∀ r i (a : 2 ≤ span r i), FitTime q (span r i) →
    q.a^(span r i) * exp (logPrice (adjusted q (span r i) a) k) ≤ 1

theorem affordable (k : ℤ) (h : L ∈ sizes) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, Affordable k q := by
  have p : 0 < L 2 / 16 := div_pos (h 2) (by norm_num)
  filter_upwards [middle h,steady_time h (fun _ v => debt_paid k v p),
    (spacing L).eventually (gt_mem_nhds zero_lt_one)] with q u z y r i a e
  let Q := adjusted q (span r i) a
  have b : L 2 / 16 / Q.a < (span r i:ℝ) := by
    have m := time_large q (u 2).1 e
    have g := q.pos
    rw [beta,mul_one,← mul_div_assoc] at m
    change L 2 / 16 / q.a < _
    refine lt_of_lt_of_le (div_lt_div_of_pos_right ?_ g) m
    linarith
  have d : blocks (L 2/16) Q ≤ span r i := (Nat.floor_lt (div_nonneg p.le Q.pos.le)).mpr b
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one q.pos.le y.le d) (exp_pos _).le).trans (z _ a e)

end YMCS.Marked.Shell.LocalPhase
end
