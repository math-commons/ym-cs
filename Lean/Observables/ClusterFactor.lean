import ClusterPair

/-!
# Factorization of ordinary products from a unique clover vacuum
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Space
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
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

open Elementary
variable {f : ℕ → ℝ} {ν B : ℝ} {w₀ : StateWord} {j₀ : ℕ}

variable {X₁ X₂ : StateWord} {U : Period → E →L[ℂ] E} {w₁ w₂ : E}

variable [CompleteSpace E]

lemma unique_projection (g : Theory l A φ) (a : UniqueVacuum A φ) (x : StateWord) :
    vacuumPart A (φ x) = kernel l x empty • φ empty := by
  obtain ⟨c,e⟩ := a _ (vac_fixed A (φ x))
  have b := vac_rest A (φ x) _ g.vacuum.2
  rw [_root_.inner_sub_right,← e,inner_smul_right,inner_self_eq_norm_sq_to_K,
    g.vacuum.1,g.products.inner] at b
  simp [sub_eq_zero] at b
  rw [b,e]

def Factors (l : ℕ) :=
  ∀ {m n : ℕ} (P : Plan m) (D : Plan n), Function.Injective P.pos → Function.Injective D.pos →
    plateau l P D = plane l P * plane l D

theorem factors (s : Scalar l r) (g : Theory l A φ) (a : UniqueVacuum A φ) : Factors l := by
  intro m n P D i j
  obtain ⟨B,_,b,c⟩ := buffer i j
  let x : StateWord := ⟨_,_,b⟩
  let y : StateWord := ⟨_,_,c⟩
  obtain ⟨μ,_,v,q⟩ := scalar_gap s
  have w := ((tendsto_const_nhds (x:=φ y)).inner (time_limit v (q g) (2*B) (φ x)) (𝕜:=ℂ))
  obtain ⟨U,h⟩ := action g.products
  obtain ⟨z,u⟩ := uniform s h g v (q g) i j
  have e : InfiniteBox.sign y.data * z = ⟪φ y,vacuumPart A (φ x)⟫_ℂ := by
    refine tendsto_nhds_unique ((u.vertical v).const_mul _) (w.congr' ?_)
    filter_upwards [eventually_ge_atTop (2*B)] with t t₀
    exact ((congrArg (inner ℂ (φ y)) (g.shifts.2 (t-2*B).toNNReal x)).trans (g.products.inner y _)).trans
      (join_time l B b c t t₀).symm
  rw [unique_projection g a,inner_smul_right,g.products.inner,Cylinder.plane_mean,
    mirror_mean] at e
  have p : plane l x.data = plane l P := (plane_translate l i (clock B)).symm
  have d : plane l (reflect y.data) = plane l D := by
    change plane l (reflect (reflect (move D (-B)))) = _
    rw [mirror_id]
    exact (plane_translate l j (clock (-B))).symm
  rw [p,d,mul_left_comm] at e
  rw [plateau_eq v u]
  exact mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [FiniteRead.parity_unit];norm_num)) e

#print axioms unique_projection
#print axioms factors

end YMCS.Marked.InfiniteBox.Space
