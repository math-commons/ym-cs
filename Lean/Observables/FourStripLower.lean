import FourStripSquare

/-!
# The stationary Gram matrix gives a lower bound on the crossed trace
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.FourStrip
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

variable [CompleteSpace E]

def transfer (A : CommonTime.Flow E) (φ : StateWord → E) (W : Fin m → StateWord) (t : ℝ≥0) :
    Grid m := fun i j => ⟪φ (W j),A.T t (φ (W i))⟫_ℂ

def projected (A : CommonTime.Flow E) (φ : StateWord → E) (W : Fin m → StateWord) :
    Grid m := fun i j => ⟪vacuumPart A (φ (W j)),vacuumPart A (φ (W i))⟫_ℂ

def massRead (M : Grid m) (A : Grid m) := (∑ i, simple M A i i).re

lemma bound_below (g : Theory l A φ) (k : 0 < c) (h : ∀ i, Short c (W i))
    (M : Grid m) (t : ℕ) :
    (massRead M (transfer A φ W (depth c+t)))^2 ≤ (∑ i, ∑ j, block M (table A φ k h t) i j).re := by
  let V (i j : Fin m) := band A φ k (W i) (h j) (depth c+t)
  let v := ∑ i, weighted (M i) V
  have a : ⟪φ empty,v⟫_ℂ = ∑ i, simple M (transfer A φ W (depth c+t)) i i := by
    simp only [v,inner_sum,weighted_test,V,coordinate g,simple]
    rfl
  have b := norm_inner_le_norm (𝕜:=ℂ) (φ empty) v
  rw [g.vacuum.1,one_mul] at b
  have z := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm ⟪φ empty,v⟫_ℂ).trans b) 2
  rw [a,sq_abs] at z
  exact z.trans_eq (norm_total M V).symm

lemma approach_projected (p : Scalar l r) (g : Theory l A φ) (W : Fin m → StateWord) (t : ℝ≥0) :
    CrossTrace.Tracks atTop (fun n : ℕ => transfer A φ W (t+n)) (projected A φ W) := by
  intro i j
  have y := (Crossing.horizontal p g (φ (W i)))
  have z := ((A.T t).continuous.tendsto _).comp y
  rw [vac_fixed _ _ t] at z
  have h := (tendsto_const_nhds (x:=φ (W j))).inner z (𝕜:=ℂ)
  rw [Doubling.vacuum_left] at h
  exact h.congr fun n => (congrArg (fun x => ⟪φ (W j),x⟫_ℂ) (A.law t n _)).symm

lemma weight_limit {F : ℕ → Grid m} {Z : Grid m} (M : Grid m) (h : CrossTrace.Tracks atTop F Z) :
    Tendsto (fun n => massRead M (F n)) atTop (𝓝 (massRead M Z)) := by
  exact (Complex.continuous_re.tendsto _).comp
    (tendsto_finsetSum _ fun i _ => contract_limit (M i) (M i) h)

theorem lower (p : Scalar l r) (g : Theory l A φ) (k : 0 < c)
    (h : ∀ i, Short c (W i)) (M : Grid m) {D : Idx m → Idx m → ℂ}
    (e : ∀ i j, Tendsto (fun t => table A φ k h t i j) atTop (𝓝 (D i j))) :
    (massRead M (projected A φ W))^2 ≤ (∑ i, ∑ j, block M D i j).re := by
  have u := weight_limit M (approach_projected p g W (depth c))
  have v := (Complex.continuous_re.tendsto _).comp
    (tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
      contract_limit (coeff M i j) (coeff M i j) (Z:=table A φ k h) e)
  exact le_of_tendsto_of_tendsto (u.pow 2) v (.of_forall (bound_below g k h M))

#print axioms bound_below
#print axioms approach_projected
#print axioms weight_limit
#print axioms lower

end YMCS.Marked.InfiniteBox.FourStrip
