import MultipleDistant

/-!
# The spatial product formula on a dense subspace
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

theorem distant (p : Scalar l r) (g : Theory l A φ) (u v a b : Packet) :
    Tendsto (fun L => ⟪run φ (far L a b),run φ (far L u v)⟫_ℂ) atTop
      (𝓝 ⟪form A φ b v,form A φ u a⟫_ℂ) := by
  induction u with
  | plus _ _ i j =>
    simp only [far_plus_left,add_left,_root_.inner_add_right]
    exact i.add j
  | weight q _ i =>
    simp only [far_scale_left,scale_left,inner_smul_right]
    exact i.const_mul _
  | atom x =>
    induction v with
    | plus _ _ i j =>
      simp only [far_plus_right,add_right,_root_.inner_add_right,_root_.inner_add_left]
      exact i.add j
    | weight q _ i =>
      simp only [far_scale_right,scale_right,inner_smul_right,inner_smul_left,starRingEnd_apply,star_star]
      exact i.const_mul _
    | atom y =>
      induction a with
      | plus _ _ i j =>
        simp only [far_plus_left,add_right,_root_.inner_add_left,_root_.inner_add_right]
        exact i.add j
      | weight q _ i =>
        simp only [far_scale_left,scale_right,inner_smul_left,inner_smul_right]
        exact i.const_mul _
      | atom x₀ =>
        induction b with
        | plus _ _ i j =>
          simp only [far_plus_right,add_left,_root_.inner_add_left]
          exact i.add j
        | weight q _ i =>
          simp only [far_scale_right,scale_left,inner_smul_left]
          exact i.const_mul _
        | atom y₀ =>
          rw [atom,atom]
          exact merge_limit p g x y x₀ y₀

lemma norm_limit (p : Scalar l r) (g : Theory l A φ) (u v : Packet) :
    Tendsto (fun L => ‖run φ (far L u v)‖^2) atTop
      (𝓝 (⟪state A φ v,state A φ u⟫_ℂ).re) := by
  apply ((Complex.continuous_re.tendsto _).comp (distant p g u v u v)).congr
  intro L
  exact Crossing.self_real _

theorem positive (p : Scalar l r) (g : Theory l A φ) (u v : Packet) :
    0 ≤ ⟪state A φ v,state A φ u⟫_ℂ := by
  refine ge_of_tendsto (distant p g u v u v) (Eventually.of_forall fun L => ?_)
  rw [inner_self_eq_norm_sq_to_K]
  change 0 ≤ (‖run φ (far L u v)‖:ℂ)^2
  rw [← Complex.ofReal_pow,Complex.nonneg_iff]
  exact ⟨sq_nonneg _,rfl⟩

#print axioms distant
#print axioms norm_limit
#print axioms positive

end YMCS.Marked.InfiniteBox.Multiples
