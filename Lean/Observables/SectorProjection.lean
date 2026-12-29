import SectorLines

/-!
# The sector projections are orthogonal on the entire Hilbert space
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

def Sectors.proj (S : Sectors A φ R₀ m) (i : Fin m) := R₀ (S.vec i)

lemma Sectors.proj_empty (e : Represents A φ R₀) (g : Theory l A φ)
    (S : Sectors A φ R₀ m) (i : Fin m) : S.proj i (φ empty) = S.vec i :=
  e.unit g (S.joint i).1

lemma Sectors.resolve (e : Represents A φ R₀) (g : Theory l A φ)
    (S : Sectors A φ R₀ m) (x : E) : ∑ i, S.proj i x = x := by
  have a := e.identity g x
  rw [← S.total,map_sum,_root_.sum_apply] at a
  exact a

lemma Sectors.own (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) (i : Fin m) : S.proj i (S.vec i) = S.vec i := by
  have y := S.resolve e g (S.vec i)
  unfold Sectors.proj at y
  rw [sum_eq_single i (fun j _ h => S.cross p g e h) (fun h => (h (mem_univ _)).elim)] at y
  exact y

lemma Sectors.sq (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) (i : Fin m) (x : E) :
    S.proj i (S.proj i x) = S.proj i x := by
  rw [Sectors.proj,e.assoc p g,show R₀ (S.vec i) (S.vec i) = _ from S.own p g e i]

lemma Sectors.zero (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) (d : i ≠ j) (x : E) : S.proj i (S.proj j x) = 0 := by
  rw [Sectors.proj,Sectors.proj,e.assoc p g,S.cross p g e d,map_zero];rfl

lemma Sectors.kill (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) (i : Fin m) (x : E) (a : S.proj i x = 0) :
    ContinuousLinearMap.adjoint (S.proj i) x = 0 := by
  have z := e.commute p g (ContinuousLinearMap.adjoint (R₀ (S.vec i)) (φ empty)) (S.vec i) x
  rw [← e.star p g] at z
  change S.proj i (ContinuousLinearMap.adjoint (S.proj i) x) =
    ContinuousLinearMap.adjoint (S.proj i) (S.proj i x) at z
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [adjoint_inner_left,z,a,map_zero,inner_zero_right]

lemma Sectors.symmetric (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) (i : Fin m) (x y : E) :
    ⟪S.proj i x,y⟫_ℂ = ⟪x,S.proj i y⟫_ℂ := by
  have h (x y : E) : ⟪S.proj i x,y⟫_ℂ = ⟪S.proj i x,S.proj i y⟫_ℂ := by
    apply sub_eq_zero.mp
    rw [← _root_.inner_sub_right,← adjoint_inner_right,S.kill p g e _ _
      (by rw [map_sub,S.sq p g e,sub_self]),inner_zero_right]
  rw [h x y,← inner_conj_symm x (S.proj i y),h y x,inner_conj_symm]

#print axioms Sectors.proj_empty
#print axioms Sectors.resolve
#print axioms Sectors.own
#print axioms Sectors.sq
#print axioms Sectors.zero
#print axioms Sectors.kill
#print axioms Sectors.symmetric

end YMCS.Marked.InfiniteBox.Multiples
