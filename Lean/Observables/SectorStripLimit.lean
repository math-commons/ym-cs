import SectorStrip

/-!
# Passing the stationary test through the strip limits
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

lemma fixed_read_limit (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (b : E) (W : Fin m → StateWord) (t : ℝ≥0) :
    CrossTrace.Tracks atTop (fun n : ℕ =>
      bandRead A φ (ContinuousLinearMap.adjoint (R₀ b)) W (t+n))
      (fixedRead A φ (ContinuousLinearMap.adjoint (R₀ b)) W) := by
  let B := ContinuousLinearMap.adjoint (R₀ b)
  intro i j
  have y := Crossing.horizontal p g (φ (W i))
  have z := ((A.T t).continuous.tendsto _).comp y
  rw [vac_fixed _ _ t] at z
  have h := (tendsto_const_nhds (x:=φ (W j))).inner
    ((B.continuous.tendsto _).comp z) (𝕜:=ℂ)
  have w : invariant A (B (vacuumPart A (φ (W i)))) := by
    unfold B
    rw [e.star p g]
    exact e.fixed g _ (vac_fixed _ _)
  have u := vac_rest A (φ (W j)) _ w
  rw [_root_.inner_sub_right] at u
  have v := congrArg (conj : ℂ → ℂ) (sub_eq_zero.mp u)
  rw [inner_conj_symm,inner_conj_symm] at v
  rw [v] at h
  exact h.congr fun n => by simp only [Function.comp_apply,bandRead,A.law,B]

theorem lower_limit (p : Scalar l r) (g : Theory l A φ) (w : Represents A φ R₀)
    (b : E) (k : 0 < c) (h : ∀ i, Short c (W i)) (M : Grid m)
    {D : Idx m → Idx m → ℂ}
    (e : ∀ i j, Tendsto (fun t => table A φ k h t i j) atTop (𝓝 (D i j))) :
    (massRead M (fixedRead A φ (ContinuousLinearMap.adjoint (R₀ b)) W))^2 ≤
      ‖b‖^2 * (∑ i, ∑ j, block M D i j).re := by
  have u := weight_limit M (fixed_read_limit p g w b W (FourStrip.depth c))
  have v := (Complex.continuous_re.tendsto _).comp
    (tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
      contract_limit (coeff M i j) (coeff M i j) (Z:=table A φ k h) e)
  exact le_of_tendsto_of_tendsto (u.pow 2) (v.const_mul (‖b‖^2))
    (.of_forall (lower_bound g w b k h M))

lemma held_fixed (g : Theory l A φ) (B : E →L[ℂ] E) (W : Fin m → StateWord) (n : ℕ) :
    fixedRead A φ B (FourStrip.centered W n) = fixedRead A φ B W := by
  funext i j
  simp only [fixedRead,FourStrip.centered,raise g]

#print axioms fixed_read_limit
#print axioms lower_limit
#print axioms held_fixed

end YMCS.Marked.InfiniteBox.Multiples
