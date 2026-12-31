import ParityProfileApprox
/-!
# Every sequence of genuine runs has an absolutely convergent three-part limit along a subsequence
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open Cluster Carry.Linked
variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    {P : Cluster.Controls} {v m : ℕ+} {j u w b : ℕ} {a : ℝ}


namespace Profile
variable {S r hL} {hg : 0 < g}

def curve (hL : 0 < L) (hg : 0 < g) (v l : ℕ+) (u : ℕ) :=
  continuumOdd hL (separationIndex v l u) hg

/-- One common subsequence, including the actual continuum response.
The total truncation bound has the original constant, even though
individual channel estimates allow a factor of three. -/
structure Limit (D : Run S r hL hg v P) (a : ℕ → ℕ) (y : Array3) : Prop where
  unbounded : Tendsto a atTop atTop
  read : ∀ b j, Tendsto (fun i => (D (a i)).terms b j) atTop (𝓝 (y b j))
  price : ∀ b j, |y b j| ≤ 3 * bound l (coefficient r g) b
  sums : ∀ j, Summable (fun n => y n j)
  response : Tendsto (curve hL hg v l ∘ a) atTop (𝓝 (total y))
  tail : ∀ b, |total y - subtotal y b| ≤ bound l (coefficient r g) b

theorem extract (hl : 2 < l.val) (small : L*g/4 ≤ 1) (D : Run S r hL hg v P)
    {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) :
    ∃ (y : Array3) (f : ℕ → ℕ), StrictMono f ∧ Limit D (a ∘ f) y := by
  let C := coefficient r g
  let e := fineError S r P v g L
  have d := error_zero r P v g L hl.le
  obtain ⟨y,f,hf,t,u⟩ := selection (fun i => (D (a i)).terms) (fun b => 3*bound l C b)
    (d.comp ha) (fun i => (D (a i)).term_price hl small)
  have j := ha.comp hf.tendsto_atTop
  have k := d.comp j
  have q := absolute hl.le u
  have w : Tendsto (bound l C) atTop (𝓝 0) := by
    have h := (radius_zero hl.le).const_mul C
    rw [mul_zero] at h
    exact h
  have b (i n) : |(curve hL hg v l ∘ (a ∘ f)) i -
      subtotal ((D ((a ∘ f) i)).terms) n| ≤ (e ∘ (a ∘ f)) i + bound l C n :=
    (D _).account hl small n
  have h := close k w b t q
  exact ⟨y,f,hf,j,t,u,q,h,close_limit k h b t⟩

#print axioms extract
end Profile
end YMCS.Torus.ParityClover.Grid
end
