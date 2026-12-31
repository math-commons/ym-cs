import JetWordTail
import LoopMarkedParity
import LoopMarkedJet

/-!
# Selection rules for rooted log coefficients

Erasing a letter with zero coefficient leaves both partition functions
unchanged. Uniqueness recovers the corresponding zeros term by term.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace YMCS.Curvature.Jet
open Vertices CountableRows Occurrence Marked.Rows
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
variable (V : Input ι α E ℂ) (P : Parameters) (s : Spare P)
variable [LinearOrder ι] [Fintype ι] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [Countable α] (μ : Measure E) [μ.IsAddHaarMeasure]
  (dim : Module.finrank ℝ E = 3) (row : Row V (twice P s))
  {B : Finset ι} {x : ι} (hx : x ∈ B)

include dim row hx


theorem erase_zero {m : α →₀ ℕ} {a : α} (ha : a ∈ m.support) (h : V.coeff a = 0) :
    jet V P s μ B x m = 0 := by
  let F := fun u => Complex.log (actual V (twice P s) μ B u /
    actual V (twice P s) μ (B.erase x) u)
  have eq (u : α → ℂ) (A : Finset ι) :
      actual V (twice P s) μ A (Isolation.keep m.support u) =
        actual V (twice P s) μ A (Isolation.keep (m.support.erase a) u) := by
    apply integral_congr_ae
    filter_upwards with X
    apply congrArg Complex.exp
    apply tsum_congr
    intro b
    by_cases e : b = a
    · subst b
      simp [Input.term,h]
    simp [Isolation.keep,e]
  exact Isolation.same (basic_cost V P s μ dim row hx).1 (f:=F)
    (fun u hu => (realized V P s μ dim row hx u hu).2.2)
    (S:=m.support) (T:=m.support.erase a)
    (fun u _ => by unfold F; rw [eq u,eq u]) m (by rfl)
    (fun b => notMem_erase _ _ (b ha))

theorem odd_zero (m : α →₀ ℕ) (h : Odd (highOrder V m)) :
    jet V P s μ B x m = 0 := by
  rw [Torus.WilsonLoop.Marked.High.jet_eq V P s μ dim row hx]
  exact Torus.WilsonLoop.Marked.High.coeff_odd V (twice P s) m μ dim row hx (still_open P s) h

#print axioms erase_zero
#print axioms odd_zero
end YMCS.Curvature.Jet
end
