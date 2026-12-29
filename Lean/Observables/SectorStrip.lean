import SectorAddition

/-!
# Testing the crossed strips against the whole stationary space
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

def bandRead (A : CommonTime.Flow E) (φ : StateWord → E) (B : E →L[ℂ] E)
    (W : Fin m → StateWord) (t : ℝ≥0) : Grid m :=
  fun i j => ⟪φ (W j),B (A.T t (φ (W i)))⟫_ℂ

def fixedRead (A : CommonTime.Flow E) (φ : StateWord → E) (B : E →L[ℂ] E)
    (W : Fin m → StateWord) : Grid m :=
  fun i j => ⟪vacuumPart A (φ (W j)),B (vacuumPart A (φ (W i)))⟫_ℂ

lemma test_band (g : Theory l A φ) (e : Represents A φ R₀)
    (k : 0 < c) (x : StateWord) (h : Short c y) (b : E) (t : ℝ≥0) :
    ⟪b,FourStrip.band A φ k x h t⟫_ℂ = ⟪φ y,ContinuousLinearMap.adjoint (R₀ b) (A.T t (φ x))⟫_ℂ := by
  have q : FourStrip.band A φ k x h t = profile A φ (advance x t) y := by
    rw [profile_band g k _ h]
    simp only [FourStrip.band,panel,NNReal.coe_zero,move_zero,advance]
  rw [q,g.shifts.2,adjoint_inner_right,← inner_conj_symm,← inner_conj_symm (R₀ b _)]
  exact congrArg (conj : ℂ → ℂ) (by
    rw [← atom]
    exact (e b (.atom _) (.atom _)).symm)

lemma lower_bound (g : Theory l A φ) (e : Represents A φ R₀) (b : E) (k : 0 < c)
    (h : ∀ i, Short c (W i)) (M : Grid m) (t : ℕ) :
    (massRead M (bandRead A φ (ContinuousLinearMap.adjoint (R₀ b)) W (FourStrip.depth c+t)))^2 ≤
      ‖b‖^2 * (∑ i, ∑ j, block M (table A φ k h t) i j).re := by
  let V (i j : Fin m) := FourStrip.band A φ k (W i) (h j) (FourStrip.depth c+t)
  let v := ∑ i, weighted (M i) V
  have a : ⟪b,v⟫_ℂ = ∑ i, simple M (bandRead A φ (ContinuousLinearMap.adjoint (R₀ b))
      W (FourStrip.depth c+t)) i i := by
    simp only [v,inner_sum,weighted_test,V,test_band g e,simple]
    rfl
  have u := norm_inner_le_norm (𝕜:=ℂ) b v
  have z := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm ⟪b,v⟫_ℂ).trans u) 2
  rw [a,sq_abs,mul_pow] at z
  exact z.trans_eq (congrArg (‖b‖^2 * ·) (norm_total M V).symm)

#print axioms test_band
#print axioms lower_bound

end YMCS.Marked.InfiniteBox.Multiples
