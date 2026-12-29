import CylinderLimit

/-!
# Half-cylinder placement with arbitrary spatial winding
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}

structure Base where
  x : ℝ
  y : ℝ
  px : 0 < x
  py : 0 < y

def Base.period (S : Base) (R : ℝ) := cell (2*R) S.x S.y

def Within (S : Base) (P : Plan m) (R : ℝ) :=
  0 < R ∧ Forward S.x S.y P ∧ ∀ j, P.pos j 2 < R

variable {S : Base}

lemma Forward.later (h : Forward X Y P) (p : 0 ≤ u) : Forward X Y (move P u) :=
  ⟨h.1.translate _,fun j => by
    simpa [move,shift,clock] using add_pos_of_pos_of_nonneg (h.2 j) p⟩

lemma within_exists (p : Forward S.x S.y P) : ∃ R, Within S P R := by
  obtain ⟨R,b,h,a⟩ := fits_exists (P:=P) ⟨p.1.inj,p.2⟩
  exact ⟨R,b,p,fun j => (abs_lt.mp (a j 2)).2⟩

lemma Within.later (p : Within S P R) (v : 0 ≤ u) (w : R+u ≤ T) : Within S (move P u) T := by
  refine ⟨by linarith [p.1],p.2.1.later v,fun j => ?_⟩
  change P.pos j 2 + u < T
  linarith [p.2.2 j]

lemma Within.clear (p : Within S P R) (d : Within S D R) : Clear (pair P D) (S.period R) := by
  have g (j) : |(pair P D).pos j 2| < R := by
    induction j using Fin.addCases with
    | left j => simpa only [pair,Fin.append_left,abs_of_pos (p.2.1.2 j)] using p.2.2 j
    | right j =>
      simpa only [pair,Fin.append_right,Function.comp_apply,negateTime,if_true,abs_neg,
        abs_of_pos (d.2.1.2 j)] using d.2.2 j
  have t : 0 < 2*R := mul_pos two_pos p.1
  refine ⟨fun i => ?_,fun j k y => ?_⟩
  · fin_cases i
    · exact S.px
    · exact S.py
    · exact t
  rcases (p.2.1.pair d.2.1) j k y with b|⟨i,e,f⟩
  · refine ⟨2,fun z e => ?_⟩
    change (pair P D).pos j 2/(2*R) - (pair P D).pos k 2/(2*R) = (z:ℝ) at e
    rw [← sub_div,div_eq_iff t.ne'] at e
    have x := abs_lt.mp (g j)
    have w := abs_lt.mp (g k)
    rcases lt_trichotomy z 0 with a|a|a
    · have u : (z:ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
      linarith [mul_le_mul_of_nonneg_right u t.le]
    · subst z;simp at e;exact b (sub_eq_zero.mp e)
    have u : (1:ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
    linarith [mul_le_mul_of_nonneg_right u t.le]
  refine ⟨i,?_⟩
  fin_cases i
  · exact f
  · exact f
  exact (e rfl).elim

#print axioms Forward.later
#print axioms within_exists
#print axioms Within.later
#print axioms Within.clear

end YMCS.Marked.InfiniteBox.Cylinder
