import CornerRow

/-!
# Use one positive matrix for all row comparisons at a polynomial cutoff
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



variable {D : Gate (model p j h) I} {A : WilsonSlice.Mat I} {q : Interior N r → ℂ}
open YMCS.StripPrice YMCS.StripPrice.Cut
open Real
open Torus.Vacuum Torus.Vacuum.Comparison

/-- This presentation of the spatial base allows direct coordinate reduction
when the number of time slices changes. -/
def seat (a b : ℕ) : Shape :=
  fun i => if i = 0 then Chart.length a else if i = 1 then Chart.length b else 1

set_option maxHeartbeats 550000 in
theorem gate (v : 0 ≤ β) (l j a b : ℕ) (z : Local r 2 f) (u : Continuous f) :
    ∃ (H : Cut.Heat) (A : WilsonSlice.Mat H.J),
      (∀ s : ℕ, 0 < s → trace (H.T^s) = (Chart.signedSum β l j (dim s a b) : ℂ)) ∧
      (∀ s : ℕ, r+1 < s →
        trace (A * H.T^(s-(r+1))) = raw β l j (dim s a b) f) ∧
      ∀ i : ℕ, 0 < i → trace ((Aᴴ * A)^i) =
        raw β l j (dim (Chart.span r i) a b) (tile r 2 i f) := by
  let D := seat a b
  obtain ⟨J,g,d,b₀,F,h,_⟩ := unpaired (filled (Row D)) l
  obtain ⟨I,w,⟨T⟩⟩ := choose_gate (Plane.model (N := D) v j h)
  obtain ⟨A,c⟩ := encode (N:=D) (p:=v) (h:=h) T u r
  refine ⟨⟨I,w,inferInstance,T.heat (sides D),T.positive⟩,A,?_,?_,?_⟩
  · rintro (_|n) q
    · omega
    obtain ⟨m,p,_⟩ := trace_lower v j l (dim (n+1) a b)
    rw [Chart.signedSum,p,Complex.ofReal_re,← p,Plane.charged (Chart.height a b q) v j h]
    exact T.trace_powers n
  · rintro (_|n) q
    · omega
    have q₀ : 0 < n+1 := by omega
    rw [Nat.succ_sub_succ_eq_sub]
    exact occupied (N:=dim (n+1) a b) (p:=v) (j:=j) (F:=F) (h:=h) (D:=T)
      (Chart.height a b q₀) (by omega : r < n) z c
  intro i q
  let s := Chart.span r i
  have d : 0 < s := by unfold s Chart.span; positivity
  have m : s-1+1 = s := Nat.sub_add_cancel d
  have e : (dim s a b 2).val = s-1+1 := (Chart.height a b d).trans m.symm
  exact repeated (N:=dim s a b) (p:=v) (j:=j) (F:=F) (h:=h) (D:=T) e z c q m

#print axioms gate

end YMCS.Marked.Corner
