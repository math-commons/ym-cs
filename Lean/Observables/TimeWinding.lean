import TimeFixedShift

/-!
# Changing time representatives before differentiating a marked reading
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Motion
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

variable {ι : Type} [Fintype ι]

open Stress.Time (anchored Units Reflected kernel)
variable {ρ : ℂ → ℝ} {j : ℕ} {D₁ : Mesh 1 → ℕ}
variable {π₀ : ℂ →L[ℝ] ℝ}
variable {E : Coordinates m} {R : Beam}

open Interior
open Response (curve)
variable {I : Type} {φ : Filter I} {U₁ V₁ T₁ : I → ℝ}
variable {p₀ : Fin m → Label} {ξ : I → Fin m → Period} {τ : Fin m → Period}
variable {S : Fin m → Bool} {d : I → ℝ}

variable {b₀ : Fin m → ℤ}

def wind (P : Plan m) (b₀ : Fin m → ℤ) (T : ℝ) : Plan m :=
  ⟨P.labels,fun j i => P.pos j i + if i = 2 then (b₀ j:ℝ)*T else 0⟩

lemma wind_coord (P : Plan m) (b₀ : Fin m → ℤ) (j : Fin m) (i : Axis) :
    (wind P b₀ T).pos j i = P.pos j i +
      ((if i = 2 then b₀ j else 0 : ℤ):ℝ)*cell T X Y i := by
  by_cases h : i = 2
  · subst i
    simp [wind,ObservationGrid.cell]
  simp [wind,h]

lemma wind_clear (c : Clear P (cell T X Y)) (b₀ : Fin m → ℤ) :
    Clear (wind P b₀ T) (cell T X Y) := by
  refine ⟨c.1,fun j k d => ?_⟩
  obtain ⟨i,y⟩ := c.2 j k d
  refine ⟨i, fun q e => ?_⟩
  let b (j : Fin m) := if i = 2 then b₀ j else 0
  have f (j : Fin m) : (wind P b₀ T).pos j i / cell T X Y i =
      P.pos j i / cell T X Y i + (b j:ℝ) := by
    rw [wind_coord (X:=X) (Y:=Y),add_div,mul_div_cancel_right₀ _ (show 0 < ObservationGrid.cell T X Y i from c.1 i).ne']
  change (wind P b₀ T).pos j i / cell T X Y i -
    (wind P b₀ T).pos k i / cell T X Y i = (q:ℝ) at e
  rw [f,f] at e
  apply y (q-b j+b k)
  simp only [location,Int.cast_add,Int.cast_sub]
  linarith

lemma wind_value (c : Clear (wind P b₀ T) (cell T X Y)) (l : ℕ) (π₀ : ℂ →L[ℝ] ℝ) :
    curve π₀ l X Y P T = curve π₀ l X Y (wind P b₀ T) T := by
  have z : wind (wind P b₀ T) (-b₀) T = P := by
    have h : (wind (wind P b₀ T) (-b₀) T).pos = P.pos := by
      funext j i
      by_cases g : i = 2 <;> simp [wind,g]
    exact congrArg (Plan.mk P.labels) h
  have h := wind_clear c (-b₀)
  rw [z] at h
  exact congrArg π₀ (InfiniteBox.periodic l h c rfl
    (fun j i => if i = 2 then b₀ j else 0) (wind_coord P b₀))

lemma wind_group (P : Plan m) (S : Fin m → Bool) (b₀ : Fin m → ℤ) (T u : ℝ) :
    wind (group P S u) b₀ T = group (wind P b₀ T) S u := by
  simp only [wind,group]
  congr 1
  funext j i
  ring

#print axioms wind_coord
#print axioms wind_clear
#print axioms wind_value
#print axioms wind_group

end YMCS.Marked.InfiniteBox.Cylinder.Motion
