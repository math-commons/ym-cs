import MultipleStationary

/-!
# The stationary vector of a signed reflected pair
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Multiples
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

open FourStrip
open SpectralPair (Approx Essential)
variable {x' y' z' q : StateWord} {t₀ : ℝ≥0}
variable [CompleteSpace E]

def cardPair (x y : StateWord) :=
  panel (room y).choose_spec.1 x (room y).choose_spec.2 0

def profile (A : CommonTime.Flow E) (φ : StateWord → E) (x y : StateWord) :=
  InfiniteBox.sign y.data • vacuumPart A (φ (cardPair x y))

lemma independent (g : Theory l A φ) (k : 0 < c) (x : StateWord) (h : Short c y) :
    vacuumPart A (φ (cardPair x y)) = vacuumPart A (φ (panel k x h 0)) := by
  apply stationary_word (u:=FourStrip.depth c) (v:=FourStrip.depth (room y).choose) g
  simp only [cardPair,panel,FourStrip.depth,move_add,add_comm ((c:ℝ)/3)]
  exact FourStrip.Rel.refl _

lemma profile_band (g : Theory l A φ) (k : 0 < c) (x : StateWord) (h : Short c y) :
    profile A φ x y = band A φ k x h 0 :=
  congrArg (InfiniteBox.sign y.data • ·) (independent g k x h)

lemma coord (g : Theory l A φ) (x y : StateWord) :
    ⟪φ empty,profile A φ x y⟫_ℂ = ⟪φ y,φ x⟫_ℂ := by
  obtain ⟨c,i,h⟩ := room y
  rw [profile_band g i x h,FourStrip.coordinate g,A.start]

lemma profile_fixed (A : CommonTime.Flow E) (φ : StateWord → E) (x y : StateWord) :
    profile A φ x y ∈ fixedSpace A :=
  Submodule.smul_mem _ _ ((fixed_iff _).mpr (vac_fixed A _))

omit [CompleteSpace E] in
lemma no_bra (x : StateWord) :
    FourStrip.Rel (pair x.data empty.data) x.data := by
  refine ⟨finCongr (Nat.add_zero _),?_,?_⟩
  all_goals
    intro j
    induction j using Fin.addCases with
    | left j =>
      simp only [pair,Fin.append_left]
      exact congrArg _ (Fin.ext rfl)
    | right j => exact Fin.elim0 j

lemma profile_empty (g : Theory l A φ) (x : StateWord) :
    profile A φ x empty = vacuumPart A (φ x) := by
  rw [profile,show InfiniteBox.sign empty.data = 1 by simp [InfiniteBox.sign,empty],one_smul]
  apply stationary_word (u:=0) (v:=FourStrip.depth (room empty).choose) g
  simp only [cardPair,panel,NNReal.coe_zero,move_zero]
  exact (no_bra x).slide _

#print axioms independent
#print axioms profile_band
#print axioms coord
#print axioms profile_fixed
#print axioms no_bra
#print axioms profile_empty

end YMCS.Marked.InfiniteBox.Multiples
