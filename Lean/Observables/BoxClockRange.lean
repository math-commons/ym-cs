import BoxClock

/-!
# Placement and periodicity at the far reflection plane
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}
variable {ι : Type} [Fintype ι] {s : ι → ℕ}
open scoped InnerProductSpace
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {t₀ t₁ b₀ R₀ : ℝ}

def Fits (P : Plan m) (R : ℝ) := 0 < R ∧ Upper P ∧ ∀ j i, |P.pos j i| < R

lemma fits_exists (h : Upper P) : ∃ R, Fits P R := by
  have u : ∀ᶠ R : ℝ in atTop, ∀ j i, |P.pos j i| < R :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_gt_atTop _
  obtain ⟨R,p,a⟩ := ((eventually_gt_atTop 0).and u).exists
  exact ⟨R,p,h,a⟩

lemma Fits.later (f : Fits P b₀) (p : 0 ≤ t₀) (q : b₀+t₀ ≤ R₀) :
    Fits (move P t₀) R₀ := by
  have l := f.1
  refine ⟨by linarith,f.2.1.move_upper t₀ p,fun j i => ?_⟩
  have h := abs_lt.mp (f.2.2 j i)
  change |P.pos j i + clock t₀ i| < R₀
  rw [abs_lt];unfold clock;split <;> constructor <;> linarith

lemma Fits.clear (p : Fits P R₀) (d : Fits D R₀) :
    Clear (pair P D) (sides R₀) := by
  have g (j i) : |(pair P D).pos j i| < R₀ := by
    induction j using Fin.addCases with
    | left j => simpa only [pair,Fin.append_left] using p.2.2 j i
    | right j =>
      by_cases q : i = 2 <;> simpa [pair,negateTime,q] using d.2.2 j i
  have t : 0 < 2*R₀ := mul_pos two_pos p.1
  refine ⟨fun _ => t,fun j k y => ?_⟩
  obtain ⟨i,b⟩ := Function.ne_iff.mp ((pair_inj p.2.1 d.2.1).ne y)
  refine ⟨i,fun z e => ?_⟩
  change (pair P D).pos j i/(2*R₀) - (pair P D).pos k i/(2*R₀) = (z:ℝ) at e
  rw [← sub_div,div_eq_iff t.ne'] at e
  have x := abs_lt.mp (g j i)
  have w := abs_lt.mp (g k i)
  rcases lt_trichotomy z 0 with a|a|a
  · have u : (z:ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    linarith [mul_le_mul_of_nonneg_right u t.le]
  · subst z;simp at e;exact b (sub_eq_zero.mp e)
  have u : (1:ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
  linarith [mul_le_mul_of_nonneg_right u t.le]

lemma wrap (l : ℕ) (P : Plan m) (R b : ℝ)
    (h : Clear (pair (move P (R-b)) (move P (R-b))) (sides R))
    (g : Clear (pair (move P (-b)) (move P (-b))) (sides R)) :
    torus l P R (R-b) = torus l P R (-b) := by
  have e := translation l h (clock (-R))
  have v := (shift_clear _ (clock (-R)) _).mpr h
  rw [balance] at e v
  let k := Fin.append (fun _ : Fin m => fun _ : Axis => (0:ℤ))
    (fun _ : Fin m => fun i : Axis => if i=2 then (1:ℤ) else 0)
  have a := periodic l v g rfl k (by
    intro j i
    induction j using Fin.addCases <;>
      simp only [pair,k,move,shift,Fin.append_left,Fin.append_right,Function.comp_apply] <;>
      by_cases t : i = 2 <;> simp [clock,sides,negateTime,t] <;> ring)
  unfold torus
  rw [e,a]

#print axioms fits_exists
#print axioms Fits.later
#print axioms Fits.clear
#print axioms wrap

end YMCS.Marked.InfiniteBox
