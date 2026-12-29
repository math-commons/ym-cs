import SignedFiveClockFace
import SignedFiveSignalRate
/-! Return from the translated row to the actual signed expectation. -/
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
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

def siteProd (S : Finset (Site N)) (u : Site N → Probe) (U : Field N) :=
  ∏ z ∈ S, (u z).f (input (slide z U))

lemma prod_meas (S : Finset (Site N)) (u : Site N → Probe) :
    Measurable (siteProd S u) := by
  apply Finset.measurable_prod
  intro z _
  exact (query N (u z)).meas.comp (slide_law z).measurable

lemma clock_read (β : ℝ) (k : ℤ) (S : Finset (Site N)) (u : Site N → Probe)
    (y : i ≤ (N 2).val) :
    ‖Torus.expectation β k (fun U => (siteProd S u U:ℂ))‖ =
      readout β k N (line S (clockIndex i) u) := by
  rw [translated (F:=fun U => (siteProd S u U:ℂ)) β k (Complex.continuous_ofReal.measurable.comp (prod_meas S u)) (clockShift N i)]
  have e (U : Field N) :
      siteProd S u (slide (clockShift N i) U) = (line S (clockIndex i) u).f (input U) := by
    refine prod_congr rfl fun x _ => ?_
    change (u x).f (input (slide x (slide (clockShift N i) U))) =
      (u x).f (Unpaired.travel (clockIndex i x) (input U))
    rw [travel_field,clock_site x y,slide_twice]
  simp only [e,readout]

theorem arbitrary_sites (p : Fund k q) (e : Echoes k l c w (j+1+1) q) (y : 0 < w)
    (v : c*MarkFlow.radius (beta 1 q.a/l) ≤ t)
    (S : Finset (Site q.sides)) (u : Site q.sides → Probe)
    (g : ∀ i ∈ S, Signal w t (u i)) (m : 4*(w*S.card) ≤ lengthT q) (a : S.Nonempty) :
    ‖Torus.expectation (beta 1 q.a) k (fun U => (siteProd S u U:ℂ))‖ ≤ (q.a^j)^S.card := by
  have n := Nat.mul_pos y (card_pos.mpr a)
  obtain ⟨i,h,b⟩ := clock_origin S (w:=w) (by change w*S.card < lengthT q; omega)
  rw [clock_read _ _ _ _ h]
  exact signal_rate p e y v g m a (clock_in q S h) b

end YMCS.Marked.Shell.LocalPhase
end
