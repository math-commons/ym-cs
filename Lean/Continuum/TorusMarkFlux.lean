import TorusMarkComponent
/-! The linear plaquette term summed over all sites is exactly the Wilson action. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Torus.Vacuum.Forest
variable {s c α P : ℝ} {m : ℕ}
variable {I : Type*} {F : Filter I} {r : I → Mesh 1} {L : Period}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (half_conj)
open YMCS.MarkedIntegral

lemma sum_back (i : Axis) (s : Bool) (f : Site N → ℝ) :
    (∑ x, f (back x i s)) = ∑ x, f x := by
  cases s
  · rfl
  exact Fintype.sum_equiv (Equiv.subRight (Pi.single i 1)) _ _ fun _ => rfl

lemma flux (U : Field N) (i : Axis) (q : Corners) :
    (∑ x, loss (blades U x i q)) = ∑ x, loss (face U x (i+1) (i+2)) := by
  let f := fun z => loss (face U z (i+1) (i+2))
  simp only [blades,leaf,loss,half_conj]
  exact (sum_back (i+2) q.2 (fun z => f (back z (i+1) q.1))).trans (sum_back (i+1) q.1 f)

theorem sum_plaquettes (U : Field N) :
    (∑ x : Site N, ∑ i, plaquettes (blades U x i)) = energy U := by
  rw [sum_comm,energy,sum_comm (s:=univ) (t:=univ) (f:=fun x i =>
    (1 - (face U x (i+1) (i+2)).val.trace.re / 2))]
  refine sum_congr rfl fun i _ => ?_
  simp only [plaquettes,← sum_div]
  rw [sum_comm]
  simp only [flux,sum_const,card_univ,Corners,Fintype.card_prod,Fintype.card_bool,
    nsmul_eq_mul]
  unfold loss halfTrace
  push_cast
  ring

end YMCS.Marked.Stencil
end
