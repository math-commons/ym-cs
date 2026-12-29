import SignedFiveBetaCell
/-! Each explicit power of inverse coupling contributes one power of the reference count. -/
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
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

lemma cell_upper (e : b ∈ betaCell q) : b ≤ 5*scaleCount q := by
  have u := e.2
  unfold rightEnd at u
  linarith [ref_ge q]

lemma beta_jet (q : Mesh 1) (h : ℕ) (u : 1 ≤ D) :
    BJet (betaCell q) D h (5*scaleCount q) (fun x : ℝ => (x:ℂ)) := by
  have a (x) (e : x ∈ betaCell q) : ‖(x:ℂ)‖ ≤ 5*scaleCount q := by
    rw [Complex.norm_real,Real.norm_of_nonneg (cell_pos e).le]
    exact cell_upper e
  cases h with
  | zero => exact a
  | succ h =>
    have p := zero_le_one.trans u
    refine ⟨a,fun _ => 1,fun x _ => ?_,(BJet.constant _ p h 1).more p ?_⟩
    · simpa only [Complex.ofReal_one] using (hasDerivAt_id' x).ofReal_comp
    rw [norm_one]
    exact one_le_mul_of_one_le_of_one_le (by linarith [ref_ge q]) u

lemma power_jet (q : Mesh 1) (h m : ℕ) (u : 1 ≤ D) :
    BJet (betaCell q) D h ((2^h*5)^m*scaleCount q^m) (fun x : ℝ => (x:ℂ)^m) := by
  have a := count_positive q
  have v := zero_le_one.trans u
  induction m with
  | zero => simpa using BJet.constant (betaCell q) v h 1
  | succ m ih =>
    have b := ih.mul (beta_jet q h u) (by positivity) (by positivity) v
    simp only [pow_succ]
    exact b.more v (by exact le_of_eq (by ring))

end YMCS.Marked.Shell.LocalPhase
end
