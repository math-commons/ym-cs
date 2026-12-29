import ElementaryPivot

/-!
# A recurrent family of stationary translates controls a rotated time difference
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Elementary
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}

lemma Still.cross (h : Still l p₀) (g : Theory l A φ) (s : Scalar l r) (q : Y₀ < X₀) :
    ‖⟪φ (linePoint p₀ Y₀),φ (linePoint p₀ X₀)⟫_ℂ‖ =
      ‖plane l (upright (backLabel p₀) (X₀-Y₀))‖ := by
  rw [norm_pair g,← h.pivot g s q]
  rfl

lemma Still.first_bound (h : Still l p₀) (g : Theory l A φ) (s : Scalar l r) :
    ‖φ (onePoint (backLabel p₀))‖^2 ≤ ‖φ (onePoint p₀)‖^2 := by
  have a := h.cross g s (show (0:ℝ)<1 by norm_num)
  rw [sub_zero] at a
  rw [norm_point g]
  change ‖plane l (upright (backLabel p₀) 1)‖ ≤ _
  rw [← a]
  have j (x : ℝ) : ‖φ (linePoint p₀ x)‖ = ‖φ (onePoint p₀)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_line g p₀ x)
  exact (norm_inner_le_norm _ _).trans_eq (by rw [j,j,sq])

lemma upright_shift (g : Theory l A φ) (p : Label) (v : 1 ≤ τ) :
    ‖plane l (upright p τ)‖ = ‖A.T ⟨τ-1,sub_nonneg.mpr v⟩ (φ (onePoint p))‖^2 := by
  let t : ℝ≥0 := ⟨τ-1,sub_nonneg.mpr v⟩
  have a : clock 1+clock t = clock τ := by
    funext i
    by_cases e : i=2 <;> simp [clock,e,t]
    change 1+(τ-1) = τ
    ring
  rw [g.shifts.2,norm_point g]
  change ‖plane l (upright p τ)‖ =
    ‖plane l (pair (atom p (clock 1+clock t)) (atom p (clock 1+clock t)))‖
  rw [a]
  rfl

lemma Still.late (h : Still l p₀) (g : Theory l A φ) (s : Scalar l r) (q : Y₀+2 ≤ X₀) :
    ‖⟪φ (linePoint p₀ Y₀),φ (linePoint p₀ X₀)⟫_ℂ‖ ≤
      ‖A.T 1 (φ (onePoint (backLabel p₀)))‖^2 := by
  have y : 1 ≤ X₀-Y₀ := by linarith
  rw [h.cross g s (by linarith),upright_shift g _ y]
  refine pow_le_pow_left₀ (norm_nonneg _) (CommonTime.decreasing A ?_ _) _
  change (1:ℝ) ≤ X₀-Y₀-1
  linarith

#print axioms Still.cross
#print axioms Still.first_bound
#print axioms upright_shift
#print axioms Still.late

end YMCS.Marked.InfiniteBox.Elementary
