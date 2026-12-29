import TimeOpen

/-!
# Two choices of empty time interval describe a relative translation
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

def group (P : Plan m) (S : Fin m → Bool) (u : ℝ) : Plan m :=
  ⟨P.labels,fun j i => P.pos j i + if S j && i == 2 then u else 0⟩

lemma group_zero (P : Plan m) (S : Fin m → Bool) : group P S 0 = P := by
  simp [group]

lemma group_limit (P : Plan m) (S : Fin m → Bool) (y : Tendsto d φ (𝓝 0))
    (j : Fin m) (i : Axis) :
    Tendsto (fun k => (group P S (d k)).pos j i) φ (𝓝 (P.pos j i)) := by
  simp only [group]
  split
  · simpa using y.const_add (P.pos j i)
  simpa only [add_zero] using (tendsto_const_nhds (f:=φ) (x:=P.pos j i))

lemma Admissible.has (h : Admissible X Y T P) (l j : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) :
    HasDerivAt (iteratedDeriv j (curve π₀ l X Y P))
      (iteratedDeriv (j+1) (curve π₀ l X Y P) T) T := by
  obtain ⟨c,b,y⟩ := h
  have a : 0 < X := c.1 0
  have d : 0 < Y := c.1 1
  exact (translated (T:=T) (A:=spatial a) (B:=spatial d) (b:=b) l c y (round_tracks P) p j).1

lemma Admissible.slope (h : Admissible X Y T P) (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) :
    HasDerivAt (curve π₀ l X Y P) (deriv (curve π₀ l X Y P) T) T := by
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using h.has l 0 p

lemma wrap (P : Plan m) (S : Fin m → Bool) (l : ℕ) (π₀ : ℂ →L[ℝ] ℝ)
    (a : Admissible X Y (T+u) (group P S u))
    (b : Admissible X Y (T+u) (group P S (-T))) :
    curve π₀ l X Y (group P S u) (T+u) = curve π₀ l X Y (group P S (-T)) (T+u) := by
  refine congrArg π₀ (InfiniteBox.periodic l a.1 b.1 rfl
    (fun j i => if S j && i == 2 then -1 else 0) ?_)
  intro j i
  simp only [group]
  fin_cases i <;> cases S j <;> simp [ObservationGrid.cell]

#print axioms group_zero
#print axioms group_limit
#print axioms Admissible.has
#print axioms Admissible.slope
#print axioms wrap

end YMCS.Marked.InfiniteBox.Cylinder.Motion
