import SectorOccurs

/-!
# Addition of two clover energies in any common stationary sector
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

open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right adjoint_adjoint)

variable {χ ψ : Packet → ℂ} {S : Sectors A φ R₀ m} {i j : Fin m}
variable {V₀ : Fin m → E}

theorem Sectors.multiply (S : Sectors A φ R₀ m) (p : Scalar l r) (g : Theory l A φ)
    (e : Represents A φ R₀) (h : S.Occurs i t₀ α) (v : S.Occurs i t₀ β₀) :
    S.Occurs i t₀ (α*β₀) := by
  obtain ⟨a,u,b⟩ := S.extract e p g h
  obtain ⟨d,y,k⟩ := S.extract e p g v
  refine S.occurs p g e (u.mul p g e y) ((S.overlap p g e i u.fixed y.fixed).mpr ?_)
  rw [S.detects p g e _ u.fixed,S.detects p g e _ y.fixed,b,k]
  exact ⟨one_ne_zero,one_ne_zero⟩

lemma energy_add (t : ℝ≥0) (x y : ℝ) :
    SpectralPair.value t (x+y) = SpectralPair.value t x * SpectralPair.value t y := by
  rw [SpectralPair.value,SpectralPair.value,SpectralPair.value,mul_add,exp_add]

theorem Sectors.add_energy (S : Sectors A φ R₀ m) (p : Scalar l r) (g : Theory l A φ)
    (e : Represents A φ R₀) (h : S.Occurs i t₀ (SpectralPair.value t₀ α))
    (v : S.Occurs i t₀ (SpectralPair.value t₀ β₀)) :
    S.Occurs i t₀ (SpectralPair.value t₀ (α+β₀)) := by
  rw [energy_add]
  exact S.multiply p g e h v

theorem unique_product (p : Scalar l r) (g : Theory l A φ)
    (k : Module.finrank ℂ (fixedSpace A) ≤ 1)
    (h : SpectralPair.Approx A t₀ α) (v : SpectralPair.Approx A t₀ β₀) :
    SpectralPair.Approx A t₀ (α*β₀) := by
  obtain ⟨R,e⟩ := representation p g
  obtain ⟨m,⟨S⟩⟩ := sectors p g e
  obtain ⟨i,h⟩ := (S.spectral_union p g e).mp h
  obtain ⟨j,v⟩ := (S.spectral_union p g e).mp v
  rw [S.count p g e] at k
  have d : j = i := Fin.ext (by omega)
  subst j
  exact Sectors.forget (S.multiply p g e h v)

theorem unique_add (p : Scalar l r) (g : Theory l A φ)
    (k : Module.finrank ℂ (fixedSpace A) ≤ 1) (i : 0 < t₀) (j : 0 < α+β₀)
    (h : SpectralPair.Approx A t₀ (SpectralPair.value t₀ α))
    (v : SpectralPair.Approx A t₀ (SpectralPair.value t₀ β₀)) :
    SpectralPair.Essential A t₀ (SpectralPair.value t₀ (α+β₀)) := by
  obtain ⟨a,b⟩ := SpectralPair.range i j
  exact SpectralPair.essential p g a.le b (by rw [energy_add]; exact unique_product p g k h v)

#print axioms Sectors.multiply
#print axioms energy_add
#print axioms Sectors.add_energy
#print axioms unique_product
#print axioms unique_add

end YMCS.Marked.InfiniteBox.Multiples
