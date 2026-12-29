import ElementaryRecur

/-!
# Two fixed label representatives detect the full excited clover sector
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Elementary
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

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}

def diagonal : Label := ⟨(2,2),le_rfl⟩
def mixed : Label := ⟨(0,1),by decide⟩

lemma label_orbits (p : Label) :
    p = diagonal ∨ p = backLabel diagonal ∨ p = backLabel (backLabel diagonal) ∨
    p = mixed ∨ p = backLabel mixed ∨ p = backLabel (backLabel mixed) := by
  revert p
  decide

lemma Quiet.of_two (s : Scalar l r) (a : Still l diagonal) (b : Still l mixed) : Quiet l := by
  obtain ⟨u,v⟩ := orbit_still s a
  obtain ⟨x,y⟩ := orbit_still s b
  intro p
  change Still l p
  rcases label_orbits p with e|e|e|e|e|e
  · exact e.symm ▸ a
  · exact e.symm ▸ u
  · exact e.symm ▸ v
  · exact e.symm ▸ b
  · exact e.symm ▸ x
  exact e.symm ▸ y

theorem two_iff (s : Scalar l r) :
    Survives l ↔ 0 < curvature l (onePoint diagonal) 0 ∨ 0 < curvature l (onePoint mixed) 0 := by
  constructor
  · intro t
    by_contra! h
    exact Constant.no_signal (Quiet.constant (Quiet.of_two s h.1 h.2) s) t
  rintro (a|a)
  · exact ⟨onePoint diagonal,a⟩
  exact ⟨onePoint mixed,a⟩

open FiniteRead (placedPair)

lemma change_of_positive (s : Scalar l r) (x : StateWord) (h : 0 < curvature l x 0) :
    plane l (placedPair x x) ≠ plane l (placedPair (advance x 1) x) := by
  intro e
  have y : kernel l x x = kernel l (advance x 1) x := by
    rw [FiniteRead.kernel_placed,e,← FiniteRead.kernel_placed]
  have b : (kernel l (advance x 1) (advance x 1)).re ≤ (kernel l x x).re :=
    diagonal_le s x.upper (show (0:ℝ) ≤ (↑(1:ℝ≥0):ℝ) from by positivity)
  rw [signal_read s,adjoint s (advance x 1) x,Complex.conj_re,← y] at h
  linarith only [h,b]

theorem two_readings (s : Scalar l r) :
    Survives l ↔ ∃ p : Label, (p = diagonal ∨ p = mixed) ∧
      plane l (placedPair (onePoint p) (onePoint p)) ≠
      plane l (placedPair (advance (onePoint p) 1) (onePoint p)) := by
  constructor
  · intro h
    rcases (two_iff s).mp h with a|a
    · exact ⟨_,.inl rfl,change_of_positive s _ a⟩
    exact ⟨_,.inr rfl,change_of_positive s _ a⟩
  rintro ⟨p,_,a⟩
  exact (FiniteRead.tests s).mpr ⟨onePoint p,a⟩

#print axioms label_orbits
#print axioms Quiet.of_two
#print axioms two_iff
#print axioms change_of_positive
#print axioms two_readings

end YMCS.Marked.InfiniteBox.Elementary
