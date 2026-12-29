import SignedFiveSamplePoint
/-! A real projection of a complex function is determined to high order by dense samples. -/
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

open Set
variable {a l w ε x y : ℝ} {u₁ u₂ : ℝ → ℝ} {P : ℂ →L[ℝ] ℝ}

def sampleA : ℕ → ℝ
  | 0 => 0
  | h+1 => 1+2*sampleA h

def sampleB : ℕ → ℝ
  | 0 => 1
  | h+1 => 3^h * sampleB h

theorem BJet.project (e : BJet (Icc a b) D h K f) (q : ∀ z, |P z| ≤ ‖z‖)
    (u : OftenSmall a b w ε (P ∘ f)) (p : 0 < w) (r₀ : a+3^h*w ≤ b)
    (l : x ∈ Icc a b) :
    |P (f x)| ≤ sampleA h * ε + sampleB h * K * (D*w)^h := by
  induction h generalizing f K w ε x with
  | zero =>
    simpa [sampleA,sampleB] using (q (f x)).trans (e.value _ l)
  | succ h ih =>
    obtain ⟨_,g,y,v⟩ := e
    have d (z) (m₀ : z ∈ Icc a b) : HasDerivAt (P ∘ f) ((P ∘ g) z) z :=
      P.hasFDerivAt.comp_hasDerivAt z (y z m₀)
    have a₀ (z : ℝ) := ih (x:=z) v (u.advance p d) (by positivity) (by rw [pow_succ,mul_assoc] at r₀; exact r₀)
    have y₀ : a+w ≤ b :=
      (add_le_add le_rfl (le_mul_of_one_le_left p.le (one_le_pow₀ (by norm_num)))).trans r₀
    exact (u.bound p y₀ d (fun z t₀ => a₀ z t₀) l).trans_eq (by
      rw [sampleA,sampleB,mul_pow D (3*w),mul_pow (3:ℝ),mul_pow D w,pow_succ,pow_succ]
      field_simp
      ring)

end YMCS.Marked.Shell.LocalPhase
end
