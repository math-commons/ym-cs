import SectorFloor

/-!
# Saturation fixes every sector probability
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

theorem Sectors.equal (S : Sectors A φ R₀ m) (p : Scalar l m) (g : Theory l A φ)
    (e : Represents A φ R₀) (i : Fin m) : S.weight i = 1/(m:ℝ) := by
  have h := S.ceiling p g e
  refine le_antisymm (le_of_not_gt fun v => ?_) (h i)
  have a := Finset.sum_lt_sum (s := univ) (f := fun _ => 1/(m:ℝ)) (g := S.weight)
    (fun j _ => h j) ⟨i,mem_univ _,v⟩
  have b : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt i.isLt)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one_div,mul_inv_cancel₀ b.ne',
    S.total_weight p g e] at a
  exact lt_irrefl _ a

theorem decomposition (p : Scalar l r) (g : Theory l A φ) :
    ∃ (R : E →L[ℂ] E →L[ℂ] E) (m : ℕ) (S : Sectors A φ R m),
      Represents A φ R ∧ Module.finrank ℂ (fixedSpace A) = m ∧ 1 ≤ m ∧ m ≤ r ∧
      (∑ i, S.weight i) = 1 ∧ (∀ i, 1/(r:ℝ) ≤ S.weight i) ∧
      (∀ t α, SpectralPair.Approx A t α ↔ ∃ i, S.Occurs i t α) ∧
      (∀ i t a b, S.Occurs i t a → S.Occurs i t b → S.Occurs i t (a*b)) := by
  obtain ⟨R,e⟩ := representation p g
  obtain ⟨m,⟨S⟩⟩ := sectors p g e
  have f := S.count p g e
  obtain ⟨_,a,b⟩ := FourStrip.dimension p g
  rw [f] at a b
  exact ⟨R,m,S,e,f,a,b,S.total_weight p g e,S.ceiling p g e,
    fun _ _ => S.spectral_union p g e,fun _ _ _ _ => S.multiply p g e⟩

#print axioms Sectors.equal
#print axioms decomposition

end YMCS.Marked.InfiniteBox.Multiples
