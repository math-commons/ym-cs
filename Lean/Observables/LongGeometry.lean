import LongAlternatives

/-!
# A common anchored torus for every long time direction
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
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}

def crossSection (n : ℕ) (M X Y : ℝ) :=
  X ∈ Set.Icc (2*(n:ℝ)) (M*(2*n)) ∧ Y ∈ Set.Icc (2*(n:ℝ)) (M*(2*n))

lemma anchor (n : ℕ) : length (3*n) = 2*(n:ℝ) := by
  unfold BoxControl.length
  push_cast
  ring

lemma grow_three : Tendsto (fun n => 3*n : ℕ → ℕ) atTop atTop :=
  tendsto_atTop_mono (fun n => show n ≤ 3*n by omega) tendsto_id

lemma grow_two : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop two_pos

lemma crossSection.pos (b : crossSection n M X Y) (q : 0 < n) : 0 < X ∧ 0 < Y :=
  ⟨lt_of_lt_of_le (by positivity) b.1.1,lt_of_lt_of_le (by positivity) b.2.1⟩

lemma crossSection.range (b : crossSection n M X Y) :
    Range n (2*max M 1) (cell (2*n) X Y) := by
  have i : M*(2*n) ≤ 2*max M 1*n := by
    rw [show M*(2*n) = 2*M*n by ring]
    gcongr
    exact le_max_left _ _
  have j : 2*(n:ℝ) ≤ 2*max M 1*n :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right two_pos.le (le_max_right _ _)) (by positivity)
  have y : 2*length n ≤ 2*(n:ℝ) := by
    unfold BoxControl.length
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  intro k
  fin_cases k
  · exact ⟨y.trans b.1.1,b.1.2.trans i⟩
  · exact ⟨y.trans b.2.1,b.2.2.trans i⟩
  exact ⟨y,j⟩

lemma clear_late (h : Function.Injective P.pos) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ X Y, crossSection n M X Y →
      ∀ T, 2*(n:ℝ) ≤ T → Clear P (cell T X Y) := by
  filter_upwards [(moved h).rooms] with n g
  intro x y b t u
  have v : ∀ i, 2*(n:ℝ) ≤ cell t x y i := by
    intro i
    fin_cases i
    · exact b.1.1
    · exact b.2.1
    exact u
  have e : (0:ℝ) < n := by exact_mod_cast g.1
  refine (shift_clear _ (offset P) _).mp (Inside.clear ⟨fun i => by linarith [v i],
    (moved h).1,fun j i => ⟨(moved h).2 j i,?_⟩⟩)
  linarith [v i,(g.2 j i).2]

#print axioms anchor
#print axioms grow_three
#print axioms grow_two
#print axioms crossSection.pos
#print axioms crossSection.range
#print axioms clear_late

end YMCS.Marked.InfiniteBox.Cylinder
