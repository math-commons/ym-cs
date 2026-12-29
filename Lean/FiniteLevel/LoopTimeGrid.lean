import LoopTimeLipschitz
/-!
# Temporal scaling on growing periodic boxes and integer sampling clocks
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

structure Grid (I : Type) where
  box : I → Shape
  beta : I → ℝ
  mesh : I → ℝ
  loops : ∀ j, ℕ → Spatial (box j)

namespace Grid
variable {I J : Type} (G : Grid I)

def along (φ : J → I) : Grid J where
  box j := G.box (φ j)
  beta j := G.beta (φ j)
  mesh j := G.mesh (φ j)
  loops j := G.loops (φ j)

def period (j : I) : ℝ := G.mesh j * ((G.box j 2).val:ℝ)

structure Grows (f : Filter I) : Prop where
  even : ∀ᶠ j in f, EvenBox (G.box j)
  thermal : ∀ᶠ j in f, 1 ≤ G.beta j
  pos : ∀ᶠ j in f, 0 < G.mesh j
  fine : Tendsto G.mesh f (𝓝 0)
  long : Tendsto G.period f atTop

def At (f : Filter I) (z : I → ℤ) (t : ℝ) :=
  Tendsto (fun j => G.mesh j * (z j:ℝ)) f (𝓝 t)

def Tracks (f : Filter I) (p : I → ℝ → ℤ) (w : Tape ℝ) :=
  ∀ x ∈ w, G.At f (fun j => p j x.1) x.1

def round (j : I) (t : ℝ) : ℤ := ⌊t / G.mesh j⌋

def sample (l : ℕ) (p : I → ℝ → ℤ) (w : Tape ℝ) (j : I) :=
  moment (G.beta j) l (G.loops j) (retime (p j) w)

def thermal (l : ℕ) := G.sample l G.round

variable {G} {f : Filter I} {g : Filter J} {φ : J → I}
variable {z u : I → ℤ} {t s : ℝ}

lemma Grows.along (a : G.Grows f) (b : Tendsto φ g f) : (G.along φ).Grows g :=
  ⟨b.eventually a.even,b.eventually a.thermal,b.eventually a.pos,a.fine.comp b,a.long.comp b⟩

lemma At.along (a : G.At f z t) (b : Tendsto φ g f) : (G.along φ).At g (z ∘ φ) t :=
  Tendsto.comp a b

lemma At.add (a : G.At f z t) (b : G.At f u s) : G.At f (fun j => z j + u j) (t+s) := by
  simp only [At,Int.cast_add,mul_add]
  exact Tendsto.add a b

lemma At.neg (a : G.At f z t) : G.At f (fun j => -z j) (-t) := by
  simp only [At,Int.cast_neg,mul_neg]
  exact Tendsto.neg a

lemma At.sub (a : G.At f z t) (b : G.At f u s) : G.At f (fun j => z j - u j) (t-s) := by
  simp only [sub_eq_add_neg]
  exact a.add b.neg

lemma at_zero (G : Grid I) (f : Filter I) : G.At f (fun _ => 0) 0 := by
  simp [At,tendsto_const_nhds]

lemma Grows.rounded (a : G.Grows f) (t : I → ℝ) {v : ℝ} (h : Tendsto t f (𝓝 v)) :
    G.At f (fun j => G.round j (t j)) v := by
  have q := h.sub a.fine
  rw [sub_zero] at q
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' q h ?_ ?_
  · filter_upwards [a.pos] with j d
    have p := (div_lt_iff₀ d).mp (Int.lt_floor_add_one (t j / G.mesh j))
    unfold round
    linarith
  filter_upwards [a.pos] with j d
  rw [mul_comm]
  exact (le_div_iff₀ d).mp (Int.floor_le _)

lemma Grows.tracks (a : G.Grows f) (w : Tape ℝ) : G.Tracks f G.round w :=
  fun _ _ => a.rounded _ tendsto_const_nhds

end Grid

#print axioms Grid.Grows.along
#print axioms Grid.At.along
#print axioms Grid.At.add
#print axioms Grid.At.neg
#print axioms Grid.At.sub
#print axioms Grid.at_zero
#print axioms Grid.Grows.rounded
#print axioms Grid.Grows.tracks

end YMCS.Torus.WilsonLoop.Time
