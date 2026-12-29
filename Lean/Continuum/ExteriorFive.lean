import ExteriorSquareFit
import ExteriorRank
/-! A sufficient five-box criterion for a finite-rank energy window.
All tolerances are explicit. They are assumptions on the model. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {D d m : ℕ} {M z b s : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

def ready (r : ℕ) (M ε : ℝ) : Prop :=
  amp r * (amp r * ε) ≤ 1/2 ∧ expense r ε ≤ 1/2 ∧
    factor r * expense r ε ≤ allowance r M 1

def ceiling (F : Box) (r : ℕ) (M : ℝ) :=
  ∀ n : ℕ, ∀ x ∈ wide r, ∀ y ∈ wide r, ∀ X,
    HeatList (fun s => F s (x*2^n) (y*2^n)) X → lowBand X r (2^n) M

lemma ready_mono (a : ready r M ε) (b : δ ≤ ε) : ready r M δ := by
  have q := zero_le_one.trans (amp_one r)
  have l := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b q) q
  have w : expense r δ ≤ expense r ε :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l (by positivity)) (by positivity)
  exact ⟨l.trans a.1,w.trans a.2.1,
    (mul_le_mul_of_nonneg_left w (factor_pos r).le).trans a.2.2⟩

theorem fit_start (a : Trace F) (hd : 0 < d) (dr : d ≤ r)
    (hm : 0 < M) (he : 0 ≤ ε) (e : ready r M ε)
    (h : ∀ t ∈ band, ∀ x ∈ band, ∀ y ∈ band, close F d z ε t x y) :
    startTest F r 1 M := by
  have q := one_pos.trans_le (amp_one r)
  have v : 0 ≤ expense r ε := by unfold expense; positivity
  refine test_from_fit (by omega : 0 < r) one_pos hm v e.2.1 e.2.2 ?_
  intro x hx y hy
  refine ⟨d,z*x*y,hd,dr,fun m j k => ?_⟩
  simp only [mul_one]
  exact time_fit a (by exact_mod_cast hd) (by exact_mod_cast dr) he e.1 h hx hy j k

theorem five_ceiling (a : Trace F) (c : ContinuousOn (onSquare F) square)
    (p : Small F D) (dr : D ≤ r) (hm : 0 < M) (e : ready r M (3440*delta F)) :
    ceiling F r M := by
  obtain ⟨d,i,j,h⟩ := a.uniform_fit c p
  have v := fit_start a i (j.trans dr) hm
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3440) a.curved.nonneg) e
    (z := F 1 1 1-log d) h
  intro n x hx y hy X w
  have u : HeatList (fun s => F s (x*(2^n*1)) (y*(2^n*1))) X := by simpa using w
  simpa only [mul_one] using exterior_criterion a (by omega : 0 < r) one_pos hm v n hx hy u

end Exterior
end YMCS.Five
end
