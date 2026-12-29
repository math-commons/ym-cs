import CornerValues
/-!
# The common mesh sees the physical volume-normalized readings at every shape
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Corner
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox FiveBox.CapSignal
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
open Torus.ShortTrace (Padded)
open Ladder
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}
variable {P : Period → ℝ} {G : ℕ → Logs}
open Plateau (whole cut)

def sample (P : Period → ℝ) (R : ℝ) : Logs := fun s =>
  Five.box P R s.1 s.2.1 s.2.2

def Measures (G : ℕ → Logs) (F : Logs) (L : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    Tendsto (fun j => value (G j) L (a,b,c)) atTop (𝓝 (value F L (a,b,c)))

lemma unprice (B : Schedule) (l j : ℕ) (h : 0 < L) (u : 0 < a) (v : 0 < b) (w : 0 < c) :
    value (Plateau.priced B l j) L (a,b,c) = value (B.logs l j) L (a,b,c) := by
  rw [value,slope,Plateau.cancel _ _ _ u v w,Plateau.cancel _ _ _ h h h,value,slope]
  simp only [vol]
  congr 1
  field_simp
  ring

theorem measure (B : Schedule) (p : Candidate 1 l P) (h : 0 < L) :
    Measures (B.logs l) (sample (relative P B.R) B.R) L := by
  intro a b c u v w
  have s := Plateau.priced_limit B p u v w
  have t := Plateau.priced_limit B p h h h
  have k := (s.sub ((t.div_const ((L:ℝ)^3)).mul_const (vol (a,b,c)))).rexp
  exact k.congr' (Eventually.of_forall fun j => unprice B l j h u v w)

theorem Measures.copy {D : ℕ → Logs} (m : Measures G F L)
    (e : ∀ s, Tendsto (fun j => D j s - G j s) atTop (𝓝 0)) :
    Measures D F L := by
  intro a b c u v w
  have z := ((e (a,b,c)).sub (((e (L,L,L)).div_const ((L:ℝ)^3)).mul_const
    (vol (a,b,c)))).rexp
  rw [zero_div,zero_mul,sub_zero,exp_zero] at z
  have y := (m a b c u v w).mul z
  rw [mul_one] at y
  refine y.congr' (Eventually.of_forall fun j => ?_)
  dsimp only [value,slope]
  rw [← exp_add]
  congr 1
  ring

theorem capped_measure (B : Schedule) (e : Even B.H) (p : Candidate 1 l P) (h : 0 < L) :
    Measures (CapSignal.logs B l) (sample (relative P B.R) B.R) L :=
  (measure B p h).copy (box_limit B e l)

#print axioms unprice
#print axioms measure
#print axioms Measures.copy
#print axioms capped_measure
end YMCS.Marked.FiniteLevel.Corner
