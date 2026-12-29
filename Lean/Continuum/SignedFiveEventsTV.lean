import SignedFiveEndRead
/-! Control complex variation by sums over events, independent of the number of outcomes. -/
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


open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

variable {H : Comparison.Test N} {Y : Site N → Comparison.Test N}
variable {E : Finset (Site N)} {B : ℝ}

variable {A : Site M → Comparison.Test M} {D : Finset (Site M)}
variable {g : Comparison.Test M} {i : Site M}

open MarkFlow
variable {q : Mesh 1} {s K c τ : ℝ} {j n w : ℕ}
variable {T : Field (Cells.fine o M) → ℂ} {z₀ : ℂ} {P : Cut o M}

open Torus.Bridge
variable {f : Site N → Probe} {S : Finset (Site N)}

variable {C : Channel q.sides M}

variable {cap : Mesh 1 → ℕ} {θ : ℝ}

variable {F₀ G₀ : Field (Cells.fine o M) → ℂ}
variable {J : Comparison.Test N} {g₀ : Comparison.Test M}

variable {P₁ P₂ : Field M → ℂ}

variable {ι : Type} [Fintype ι] {Z₁ : ι → Comparison.Test N} {Z₂ : ι → Comparison.Test M}

lemma real_events (f : ι → ℝ) (h : ∀ S : Finset ι, |∑ i ∈ S, f i| ≤ c) :
    ∑ i, |f i| ≤ 2*c := by
  let S := univ.filter (fun i => 0 ≤ f i)
  have p : (∑ i ∈ S, |f i|) = ∑ i ∈ S, f i :=
    sum_congr rfl fun _ e => abs_of_nonneg (mem_filter.mp e).2
  have n : (∑ i ∈ univ \ S, |f i|) = -(∑ i ∈ univ \ S, f i) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i e => abs_of_neg (lt_of_not_ge
      (fun b => (mem_sdiff.mp e).2 (mem_filter.mpr ⟨mem_univ _,b⟩)))
  rw [← sum_sdiff (subset_univ S),p,n,two_mul]
  exact add_le_add ((neg_le_abs _).trans (h _)) ((le_abs_self _).trans (h _))

lemma complex_events (f : ι → ℂ) (h : ∀ S : Finset ι, ‖∑ i ∈ S, f i‖ ≤ c) :
    ∑ i, ‖f i‖ ≤ 4*c := by
  have p := real_events (fun i => (f i).re) (c:=c)
    (fun S => by rw [← Complex.re_sum]; exact (Complex.abs_re_le_norm _).trans (h S))
  have a := real_events (fun i => (f i).im) (c:=c)
    (fun S => by rw [← Complex.im_sum]; exact (Complex.abs_im_le_norm _).trans (h S))
  exact (sum_le_sum fun i _ => Complex.norm_le_abs_re_add_abs_im (f i)).trans
    (by rw [sum_add_distrib]; linarith only [p,a])

end YMCS.Marked.Shell.LocalPhase
end
