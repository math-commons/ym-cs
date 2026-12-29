import SectorWeights

/-!
# The exact sector overlap in a product of stationary vectors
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

lemma Sectors.comm_time (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) (i : Fin m) (t : ℝ≥0) (x : E) :
    A.T t (S.proj i x) = S.proj i (A.T t x) := e.commutes g _ _ _

lemma Sectors.contraction (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) (i : Fin m) (x : E) : ‖S.proj i x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← S.parseval p g e x]
  exact single_le_sum (f:=fun j => ‖S.proj j x‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)

lemma Sectors.detects (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) (i : Fin m) (h : invariant A b₀) :
    S.proj i b₀ ≠ 0 ↔ ⟪S.vec i,b₀⟫_ℂ ≠ 0 := by
  obtain ⟨c,z⟩ := S.single p g e i h
  have a : ⟪S.vec i,b₀⟫_ℂ = ⟪S.vec i,S.proj i b₀⟫_ℂ := by
    rw [← S.symmetric p g e,S.own p g e]
  rw [a,z,inner_smul_right]
  simp only [ne_eq,mul_eq_zero,smul_eq_zero,inner_self_eq_zero,S.live,or_false]

lemma Sectors.overlap (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) (i : Fin m) (a : invariant A a₀) (b : invariant A b₀) :
    S.proj i (R₀ a₀ b₀) ≠ 0 ↔ S.proj i a₀ ≠ 0 ∧ S.proj i b₀ ≠ 0 := by
  obtain ⟨u,h⟩ := S.single p g e i a
  obtain ⟨v,k⟩ := S.single p g e i b
  have q : S.proj i (R₀ a₀ b₀) = R₀ (S.proj i a₀) (S.proj i b₀) := by
    rw [Sectors.proj,← e.assoc p g (S.vec i) a₀ (R₀ (S.vec i) b₀),
      e.commute p g (S.vec i) a₀ b₀]
    exact (S.sq p g e i (R₀ a₀ b₀)).symm
  rw [q,h,k,op_scale,map_smul,show R₀ (S.vec i) (S.vec i) = _ from S.own p g e i]
  simp only [ne_eq,smul_eq_zero,S.live,or_false,not_or]

theorem Sectors.present (e : Represents A φ R₀) (g : Theory l A φ)
    (S : Sectors A φ R₀ m) (b : b₀ ≠ 0) : ∃ i, S.proj i b₀ ≠ 0 := by
  by_contra! w
  have v := S.resolve e g b₀
  simp only [w,sum_const_zero] at v
  exact b v.symm

#print axioms Sectors.comm_time
#print axioms Sectors.contraction
#print axioms Sectors.detects
#print axioms Sectors.overlap
#print axioms Sectors.present

end YMCS.Marked.InfiniteBox.Multiples
