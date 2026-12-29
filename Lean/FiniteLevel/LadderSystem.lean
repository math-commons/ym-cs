import WilsonIdentities
import PlateauCost
/-!
# Simultaneous rectangular traces, characters and tilted cuts at each Wilson mesh
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Ladder
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox FiveBox.CapSignal
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
open Momentum Projection
variable {W : Shifts} {A : Sectors}

structure System (B : Schedule) (l j : ℕ) where
  shift : Shifts
  sectors : Sectors
  modes : Modes
  law : Resolution (B.logs l j) shift sectors
  shape : Geometry shift
  label : Labels B l j sectors modes

theorem supplied {V : ℕ → Shifts} (w : ∀ n, ∃ a, Momentum.Realizes (V n) a)
    (g : ∀ n, Exact (V n)) (k : ∀ t x y, 0 < t → 0 < x → 0 < y → Even x →
      Tendsto (fun n => (V n t x y 0).re) atTop (𝓝 (primed (B.logs l j) (t,x,y)))) :
    Nonempty (System B l j) := by
  choose a d using w
  have s : Approximates (B.logs l j) a := by
    refine ⟨fun n => (d n).pieces,?_⟩
    intro t x y p q v e
    exact (k t x y p q v e).congr (fun n => by
      rw [(d n).read t x y p q v e,wave_zero])
  obtain ⟨f,m,y,b⟩ := s.select
  have a₁ := b.resolution m s
  obtain ⟨U,h⟩ := a₁.labels
  exact ⟨_,_,U,a₁,b.geometry d g,h⟩

theorem system (B : Schedule) (l j : ℕ) : Nonempty (System B l j) := by
  have e : 0 ≤ beta 1 (B.spacing j) := by
    have z := B.spacing_pos j
    unfold beta
    positivity
  choose W A b g z using (fun n => Periods.packet e n l (B.count_two j))
  let P := FiveBox.bulk (B.logs l j)
  apply supplied (V:=fun n => remove P (W n))
    (fun n => (b n).remove_bulk _) (fun n => (g n).remove_bulk _)
  intro t x y p q v h
  exact (zero_shift B l j p q v).congr (fun n => by
    simp only [remove,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      z n _ _ _ p q v h,P])

lemma System.rules (S : System B l j) (r : ℕ) : Rules r (B.rate l j r S.modes) :=
  B.rules l j r S.modes ((S.label.tilted S.law S.shape).cuts.extend r)

#print axioms supplied
#print axioms system
#print axioms System.rules
end YMCS.Marked.FiniteLevel.Ladder
