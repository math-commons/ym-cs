import CloverResponseShell
/-! A sharp sufficient finite-scale condition for an inverse sixth-power bound on the squared exterior signal. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}

lemma dyadic (g : 0 ≤ β) (a : ℝ) (x : Site N) (p : Label) (q : 0 ≤ ρ) :
    63 * signal (2*ρ) a β x p ≤ shellEnergy ρ (2*ρ) a β x p ↔
      64 * signal (2*ρ) a β x p ≤ signal ρ a β x p := by
  rw [shell_eq (by linarith : ρ ≤ 2*ρ) g]
  constructor <;> intro h <;> linarith

theorem critical (g : 0 ≤ β) (a : ℝ) (x : Site N) (p : Label) (q : 0 ≤ ρ)
    (m : ℕ)
    (h : ∀ j < m, let r := 2^j * ρ
      63 * signal (2*r) a β x p ≤ shellEnergy r (2*r) a β x p) :
    (2^m * ρ)^6 * signal (2^m * ρ) a β x p ≤ ρ^6 * signal ρ a β x p := by
  induction m with
  | zero => simp
  | succ m ih =>
    have v := (dyadic g a x p (show 0 ≤ 2^m * ρ by positivity)).mp (h m (Nat.lt_succ_self _))
    have e := mul_le_mul_of_nonneg_left v (pow_nonneg (show 0 ≤ 2^m * ρ by positivity) 6)
    rw [pow_succ' (2:ℝ) m,mul_assoc (2:ℝ) (2^m)]
    refine le_trans ?_ (e.trans (ih (fun j y => h j (by omega))))
    exact le_of_eq (by ring)

end YMCS.Marked.Replicas
end
