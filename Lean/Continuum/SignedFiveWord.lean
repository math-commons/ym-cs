import SignedFiveScale
/-! The clover centers and the joint numerator use exactly the same collection of cuts. -/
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

variable {n i : ℕ} {v u B C δ : ℝ} {f : Probe}
variable {x : Fin n → Site N} {s : Fin n → Probe} {t : Fin n → ℝ}
variable {A : Fin n → Field N → ℂ}

def cutCenter (β : ℝ) (k : ℤ) (x : Fin n → Site N) (v : ℝ) (p : Fin n → Label) :=
  fun j => law β k x v (fieldAt x β p j)

def intrinsic (β : ℝ) (k : ℤ) (x : Fin n → Site N) (v : ℝ) (p : Fin n → Label) :=
  law β k x v (shifted β p x (cutCenter β k x v p))

lemma old_array (x : Fin n → Site N) (β : ℝ) (k : ℤ) (C : ℝ) (p : Fin n → Label) :
    expectation β k (scatter x (rebase C (basis N β p) (means β k x (basis N β p)))) =
      expectation β k (shifted β p x (fun j => target β k (p j) (x j))) / (markScale C β : ℂ)^n := by
  have y : means β k x (basis N β p) =
      fun j => target β k (p j) (x j) / (β:ℂ) := by
    funext j
    rw [means,at_one,expect_div]
    rfl
  rw [y,scaled_array,expect_div]

lemma recent_array (x : Fin n → Site N) (β : ℝ) (k : ℤ) (v C : ℝ) (p : Fin n → Label) :
    law β k x v (scatter x (rebase C (basis N β p) (newMeans β k x v (basis N β p)))) =
      intrinsic β k x v p / (markScale C β : ℂ)^n := by
  have y : newMeans β k x v (basis N β p) =
      fun j => cutCenter β k x v p j / (β:ℂ) := by
    funext j
    rw [newMeans,at_one,law_div]
    rfl
  rw [y,scaled_array,law_div]
  rfl

lemma Joint.clovers (q : Joint β k x v C u) (b : 1 ≤ C) (d : u ≤ 1)
    (h : Wide N) (g : 0 < β) (p : Fin n → Label) :
    ‖intrinsic β k x v p -
      expectation β k (shifted β p x (fun j => target β k (p j) (x j)))‖ ≤
        ((n:ℝ)+1)*u*(markScale C β)^n := by
  have y := q.centered (A:=basis N β p) b d (fun j => palm_box h g _)
  have l : 0 < markScale C β := mul_pos g (by linarith)
  rw [recent_array,old_array,← sub_div,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg l.le,div_le_iff₀ (pow_pos l n)] at y
  exact y

end YMCS.Marked.Shell.LocalPhase
end
