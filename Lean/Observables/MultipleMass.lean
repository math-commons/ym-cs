import MultipleExtract

/-!
# All positive integral multiples of the sharp clover mass are essential energies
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
variable {X₁ X₂ Y₁ Y₂ : Packet}
variable {R₀ : E →L[ℂ] E →L[ℂ] E} {b₀ a₀ v₀ : E}
open SpectralPair (deviation)
variable {α β₀ δ ε : ℝ} {f₁ f₂ : ℕ → Packet}

lemma multiple (t : ℝ≥0) (m : ℝ) (n : ℕ) :
    SpectralPair.value t (n*m) = SpectralPair.value t m ^ n := by
  rw [SpectralPair.value,SpectralPair.value,← Real.exp_nat_mul]
  congr 1
  ring

theorem essential_powers (p : Scalar l r) (g : Theory l A φ)
    (a : 0 ≤ α) (b : α < 1) (h : SpectralPair.Approx A t₀ α) (i : 0 < n) :
    SpectralPair.Essential A t₀ (α^n) :=
  SpectralPair.essential p g (pow_nonneg a _) (pow_lt_one₀ a b i.ne') (all_powers p g h i)

theorem multiples (p : Scalar l r) (g : Theory l A φ) (h : Survives l)
    (i : 0 < t₀) (j : 0 < n) :
    SpectralPair.Essential A t₀ (SpectralPair.value t₀ (n*Mass.gap l)) := by
  obtain ⟨a,b⟩ := SpectralPair.range i (Mass.exact_gap p h g).1
  rw [multiple]
  exact essential_powers p g a.le b (SpectralPair.edge p g h i) j

theorem physical (p : Scalar l r) (g : Theory l A φ) (h : Survives l) :
    0 < Mass.gap l ∧ ∀ t : ℝ≥0, 0 < t → SpectralPair.Essential A t 0 ∧
      ∀ n : ℕ, 0 < n → SpectralPair.Essential A t (exp (-(t:ℝ) * (n * Mass.gap l))) :=
  ⟨(Mass.exact_gap p h g).1,fun _ i =>
    ⟨(SpectralPair.zero_iff p g i).mpr h,fun _ j => multiples p g h i j⟩⟩

#print axioms multiple
#print axioms essential_powers
#print axioms multiples
#print axioms physical

end YMCS.Marked.InfiniteBox.Multiples
