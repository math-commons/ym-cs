import QuantizeInteger

/-!
# Closure of joint Gram data with different spaces at each cutoff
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


abbrev Pairs (m : ℕ) := Fin m × Fin m
abbrev Table (m : ℕ) := Pairs m → Pairs m → ℂ
abbrev Triple (m : ℕ) := Grid m × Grid m × Table m

def tables (A B : Fin m → Mat I) : Triple m :=
  (fun i j => LengthChange.gram (A i) (A j),fun i j => LengthChange.gram (B i) (B j),
    fun i j => LengthChange.gram (A i.1*B i.2) (A j.1*B j.2))

structure Sample (o : Fin m) where
  index : Type
  finite : Fintype index
  front : Fin m → Mat index
  back : Fin m → Mat index
  blank : (back o)ᴴ = back o
  power : letI := finite
          front o = back o * back o

def Sample.read {o : Fin m} (s : Sample o) : Triple m :=
  letI := s.finite
  tables s.front s.back

def Fits (o : Fin m) (P Q : Grid m) (D : Table m) :=
  (P,Q,D) ∈ closure (Set.range (Sample.read (o:=o)))

variable {o : Fin m} {P Q : Grid m} {D : Table m} {α : Type} {L : Filter α}
  {P' Q' : α → Grid m} {D' : α → Table m}

lemma fits (A B : Fin m → Mat I) (e : (B o)ᴴ = B o) (h : A o = B o*B o) :
    (tables A B) ∈ closure (Set.range (Sample.read (o:=o))) :=
  subset_closure ⟨⟨I,‹_›,A,B,e,h⟩,rfl⟩

lemma Fits.limit [L.NeBot] (p : Tracks L P' P) (q : Tracks L Q' Q)
    (d : ∀ i j, Tendsto (fun t => D' t i j) L (𝓝 (D i j)))
    (h : ∀ᶠ t in L, Fits o (P' t) (Q' t) (D' t)) : Fits o P Q D := by
  have a : Tendsto P' L (𝓝 P) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (p i)
  have b : Tendsto Q' L (𝓝 Q) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (q i)
  have c : Tendsto D' L (𝓝 D) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (d i)
  exact isClosed_closure.mem_of_tendsto (a.prodMk_nhds (b.prodMk_nhds c)) h

lemma Fits.approximate (h : Fits o P Q D) :
    ∃ s : ℕ → Sample o, Tendsto (fun n => (s n).read) atTop (𝓝 (P,Q,D)) := by
  obtain ⟨x,v,w⟩ := mem_closure_iff_seq_limit.mp h
  choose s e using v
  exact ⟨s,by simpa only [e] using w⟩

#print axioms fits
#print axioms Fits.limit
#print axioms Fits.approximate

end YMCS.Marked.Quantize
