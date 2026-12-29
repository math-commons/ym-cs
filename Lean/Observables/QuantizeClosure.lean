import QuantizeScale

/-!
# Simultaneous approximation and rescaling of Gram data
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Quantize
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Padding
variable {u v w c d : ℕ}


open scoped Matrix.Norms.Frobenius
variable {x y z : ℝ}

open CrossTrace (Grid Tests Probe approx raw prob Tracks duo earlyPart latePart)


variable {o : Fin m} {P Q : Grid m} {D : Table m}
variable {α : Type} {L : Filter α} {P' Q' : α → Grid m} {D' : α → Table m}

lemma Fits.samples (h : Fits o P Q D) :
    ∃ s : ℕ → Sample o, Tracks atTop (fun n => (s n).read.1) P ∧
      Tracks atTop (fun n => (s n).read.2.1) Q ∧
      ∀ i j, Tendsto (fun n => (s n).read.2.2 i j) atTop (𝓝 (D i j)) := by
  obtain ⟨s,e⟩ := h.approximate
  rw [nhds_prod_eq,nhds_prod_eq] at e
  exact ⟨s,fun i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp e.fst i) j,
    fun i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp e.snd.fst i) j,
    fun i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp e.snd.snd i) j⟩

lemma Fits.scale (h : Fits o P Q D) (z : ℝ) :
    Fits o (rate (z^4) P) (rate (z^2) Q) (rate (z^6) D) := by
  obtain ⟨s,a,b,c⟩ := h.samples
  exact Fits.limit (rate_limit tendsto_const_nhds a)
    (rate_limit tendsto_const_nhds b) (rate_limit tendsto_const_nhds c)
    (.of_forall fun n => scaled_sample (s n) z)

lemma Fits.pass [L.NeBot] {a b c : α → ℝ}
    (u : Tendsto a L (𝓝 x)) (v : Tendsto b L (𝓝 y)) (w : Tendsto c L (𝓝 z))
    (p : Tracks L P' P) (q : Tracks L Q' Q)
    (d : ∀ i j, Tendsto (fun t => D' t i j) L (𝓝 (D i j)))
    (h : ∀ᶠ t in L, Fits o (rate (a t) (P' t)) (rate (b t) (Q' t)) (rate (c t) (D' t))) :
    Fits o (rate x P) (rate y Q) (rate z D) :=
  Fits.limit (rate_limit u p) (rate_limit v q) (rate_limit w d) h

#print axioms Fits.samples
#print axioms Fits.scale
#print axioms Fits.pass

end YMCS.Marked.Quantize
