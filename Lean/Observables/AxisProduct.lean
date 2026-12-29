import AxisShared

/-!
# The stationary product formula along either spatial axis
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

variable {k : Axis} {T₀ : ℝ}

omit [CompleteSpace E] in
lemma along_empty (g : Theory l A φ) (v : k ≠ 2) (w : StateWord) :
    ∀ᶠ L in atTop, φ (along k empty w L) = φ w := by
  filter_upwards [along_rel v empty w] with L h
  refine reorder g (x:=along k empty w L) (y:=w) (h.trans ?_)
  refine ⟨finCongr (zero_add w.count),?_,?_⟩
  all_goals
    intro j
    induction j using Fin.addCases with
    | left j => exact Fin.elim0 j
    | right j =>
      simp only [Space.joined,Fin.append_right]
      exact congrArg _ (Fin.ext (Nat.zero_add j.val).symm)


lemma along_atom (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (v : k ≠ 2) (x y z : StateWord) :
    Tendsto (fun L => ⟪φ z,φ (along k x y L)⟫_ℂ) atTop
      (𝓝 ⟪φ z,R₀ (vacuumPart A (φ x)) (φ y)⟫_ℂ) := by
  have t := along_limit p g v x y empty z
  rw [profile_empty g,← atom,← e] at t
  exact t.congr' ((along_empty g v z).mono fun L h => by rw [h])

lemma along_weak (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (v : k ≠ 2) (x y : StateWord) (z : E) :
    Tendsto (fun L => ⟪z,φ (along k x y L)⟫_ℂ) atTop
      (𝓝 ⟪z,R₀ (vacuumPart A (φ x)) (φ y)⟫_ℂ) := by
  have t : Tendsto (fun L => ‖φ (along k x y L)‖^2) atTop
      (𝓝 (⟪profile A φ y y,profile A φ x x⟫_ℂ).re) := by
    apply ((Complex.continuous_re.tendsto _).comp (along_limit p g v x y x y)).congr
    intro L
    exact Crossing.self_real _
  have j := t.sqrt
  simp only [sqrt_sq (norm_nonneg _)] at j
  refine dense_test g j (fun u => ?_) z
  induction u with
  | atom w => exact along_atom p g e v x y w
  | plus _ _ a b =>
    simp only [run,_root_.inner_add_left]
    exact a.add b
  | weight c _ a =>
    simp only [run,inner_smul_left]
    exact a.const_mul _

theorem along_product (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (v : k ≠ 2) (x y : StateWord) :
    Tendsto (fun L => vacuumPart A (φ (along k x y L))) atTop
      (𝓝 (R₀ (vacuumPart A (φ x)) (vacuumPart A (φ y)))) := by
  haveI := (FourStrip.dimension p g).1
  rw [← e.projection p g]
  exact projected_limit (along_weak p g e v x y)

#print axioms along_empty
#print axioms along_atom
#print axioms along_weak
#print axioms along_product

end YMCS.Marked.InfiniteBox.Multiples
