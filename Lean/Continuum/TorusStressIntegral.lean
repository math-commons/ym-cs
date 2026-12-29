import TorusStressContact
import TorusStressMixed
/-! Interval integrals through multiplier one and their exact primitive identity. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

variable {q : Mesh 1} {Q : ι → Mesh 1} {T : ι → ℝ}
open Shell.LocalPhase Cyclic
variable {N : Shape} {β : ℝ}

def thru (f : ℝ → ℝ) (t : ℝ) := ∫ s in (1:ℝ)..t, f s

def OnPos (f : ℝ → ℝ) : Prop := ∀ s : ℝ, 0 < s → ContinuousAt f s

lemma pos_span (p : 0 < t) {x : ℝ} (m : x ∈ Set.uIcc 1 t) : 0 < x :=
  lt_of_lt_of_le (lt_min one_pos p) m.1

lemma OnPos.on_span (h : OnPos f) (p : 0 < t) : ContinuousOn f (Set.uIcc 1 t) :=
  fun _ m => (h _ (pos_span p m)).continuousWithinAt

lemma OnPos.primitive (h : OnPos f) (p : 0 < t) : HasDerivAt (thru f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.on_span p).intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter (s:=Set.Ioi 0) isOpen_Ioi h t p) (h t p)

lemma mark_cont (q : Mesh 1) (k : ℤ) : OnPos (mark q k) :=
  fun _ p => (mark_deriv q k p).continuousAt

lemma extra_cont (q : Mesh 1) (k : ℤ) : OnPos (contact q k) :=
  fun t p => contact_cont q k p (mark_cont q k t p)

lemma thru_mark (k : ℤ) : Primitive (fun q => thru (mark q k)) (fun q => mark q k) :=
  fun q _ => (mark_cont q k).primitive

lemma thru_drive (q : Mesh 1) (k : ℤ) (p : 0 < t) :
    thru (drive q k) t = balance q k t - balance q k 1 := Stencil.interval q k one_pos p

theorem thru_split (q : Mesh 1) (k : ℤ) (p : 0 < t) :
    3 * (∏ i, lengths q i) * thru (mark q k) t + thru (contact q k) t =
      -2 * (balance q k t - balance q k 1) := by
  rw [← thru_drive q k p,thru,thru,thru,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add]
  · exact intervalIntegral.integral_congr fun _ e => splitting q k (pos_span p e)
  · exact (continuousOn_const.mul ((mark_cont q k).on_span p)).intervalIntegrable
  exact ((extra_cont q k).on_span p).intervalIntegrable

end YMCS.Marked.Stress
end
