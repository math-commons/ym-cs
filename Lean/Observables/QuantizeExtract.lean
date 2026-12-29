import QuantizeCompress

/-!
# An integer summand from a realized two-point subtable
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

open InfiniteBox.FourStrip (contract contract_limit)
variable {t₀ : Fin n} {U : Fin n → Fin m → ℂ}

lemma mass_from {ι : ℕ → Type} [∀ n, Fintype (ι n)] {A : Chain ι} {c : ℂ}
    (h : Tendsto (fun n => LengthChange.gram (A n) (A n)) atTop (𝓝 c)) :
    Mass A c.re := by
  simp only [Mass,hs]
  exact (Complex.continuous_re.tendsto _).comp h

lemma read_from {ι : ℕ → Type} [∀ n, Fintype (ι n)] {A B : Chain ι} {c : ℂ}
    (h : Tendsto (fun n => LengthChange.gram (A n) (B n)) atTop (𝓝 c)) :
    Read (dag B*A) c.re :=
  (Complex.continuous_re.tendsto _).comp h

set_option maxHeartbeats 1000000 in
theorem Fits.integer (f : Fits o P P D) (i : Fin m)
    (blank : (D (o,o) (o,o)).re = (P o o).re)
    (h : (D (i,i) (i,i)).re = (P i i).re)
    (k : (D (i,o) (i,o)).re = (P i i).re)
    (l : (D (o,i) (o,i)).re = (P i i).re)
    (u : (D (i,i) (i,o)).re = (P i i).re)
    (v : (D (i,i) (o,i)).re = (P i i).re)
    (w : (D (i,i) (o,o)).re = (P i i).re) :
    ∃ n : ℕ, (n:ℝ) = (P i i).re := by
  obtain ⟨s,a,b,c⟩ := f.samples
  let ι := fun n => (s n).index
  letI : ∀ n, Fintype (ι n) := fun n => (s n).finite
  let A : Fin m → Chain ι := fun j n => (s n).front j
  let B : Fin m → Chain ι := fun j n => (s n).back j
  have e : dag (B o) = B o := funext fun n => (s n).blank
  have p : A o = B o * B o := funext fun n => (s n).power
  have a' (j) := mass_from (A:=A j) (a j j)
  have b' (j) := mass_from (A:=B j) (b j j)
  have c' (j k) := mass_from (A:=A j*B k) (c (j,k) (j,k))
  have r' (j k) := read_from (A:=A i*B i) (B:=A j*B k) (c (i,i) (j,k))
  refine Quantize.integer e (b' o) ?_ ?_ (a' i) (b' i) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← p];exact a' o
  · rw [← p,← blank];exact c' o o
  · rw [← h];exact c' i i
  · rw [← k];exact c' i o
  · rw [← p,← l];exact c' o i
  · rw [← u];exact r' i o
  · rw [← p,← v];exact r' o i
  · rw [← p,← w];exact r' o o

#print axioms mass_from
#print axioms read_from
#print axioms Fits.integer

end YMCS.Marked.Quantize
