import ElementaryStill

/-!
# An equal-time pair as a limit of reflected pairs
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

def spot (x t : ℝ) : Period := ![2*x,0,t]

lemma spot_time (x t : ℝ) : spot x t 2 = t := rfl

lemma spot_parallel (x s t : ℝ) : Parallel (spot x s) (spot x t) := by
  intro k e
  fin_cases k
  · rfl
  · rfl
  exact (e rfl).elim

def linePoint (p : Label) (x : ℝ) := point p (spot x 1) one_pos

def horizontal (p : Label) (x y t : ℝ) := pair (atom p (spot x t)) (atom p (spot y t))

lemma horizontal_inj (p : Label) (t : ℝ) (h : Y₀ < X₀) :
    Function.Injective (horizontal p X₀ Y₀ t).pos := by
  intro i j e
  have q := congrFun e 0
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · congr 1
    exact Subsingleton.elim _ _
  · simp only [horizontal,pair,Fin.append_left,Fin.append_right,atom,
      Function.comp_apply,negateTime,show (0:Axis) ≠ 2 by decide,if_false] at q
    change 2*X₀ = 2*Y₀ at q
    linarith
  · simp only [horizontal,pair,Fin.append_left,Fin.append_right,atom,
      Function.comp_apply,negateTime,show (0:Axis) ≠ 2 by decide,if_false] at q
    change 2*Y₀ = 2*X₀ at q
    linarith
  congr 1
  exact Subsingleton.elim _ _

lemma horizontal_continuous (p : Label) (x y : ℝ) :
    Continuous (fun t => (horizontal p x y t).pos) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  induction i using Fin.addCases
  · simp only [horizontal,pair,Fin.append_left,atom]
    fin_cases j <;> simp [spot] <;> fun_prop
  simp only [horizontal,pair,Fin.append_right,atom,Function.comp_apply,negateTime]
  fin_cases j <;> simp [spot] <;> fun_prop

lemma Still.line (h : Still l p₀) (g : Theory l A φ) (x y : ℝ) (v : 0 < τ) :
    plane l (horizontal p₀ x y 1) = plane l (horizontal p₀ x y τ) := by
  have a := h.parallel g (u:=spot x 1) (v:=spot x τ) one_pos v (spot_parallel _ _ _)
  have b := h.parallel g (u:=spot y 1) (v:=spot y τ) one_pos v (spot_parallel _ _ _)
  have t : ⟪φ (linePoint p₀ y),φ (linePoint p₀ x)⟫_ℂ =
      ⟪φ (point p₀ (spot y τ) v),φ (point p₀ (spot x τ) v)⟫_ℂ := by
    rw [linePoint,linePoint,a,b]
  rw [g.products.inner,g.products.inner] at t
  have z : InfiniteBox.sign (linePoint p₀ y).data ≠ 0 :=
    norm_pos_iff.mp ((FiniteRead.parity_unit _).symm ▸ one_pos)
  exact mul_left_cancel₀ z t

theorem Still.at_zero_height (h : Still l p₀) (g : Theory l A φ) (s : Scalar l r) (q : Y₀ < X₀) :
    plane l (horizontal p₀ X₀ Y₀ 1) = plane l (horizontal p₀ X₀ Y₀ 0) := by
  have a := (plane_continuous s (horizontal p₀ X₀ Y₀ 0).labels (horizontal_inj p₀ 0 q)).tendsto
  have b := a.comp (((horizontal_continuous p₀ X₀ Y₀).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) b
  filter_upwards [self_mem_nhdsWithin] with t v
  exact h.line g _ _ v

#print axioms spot_time
#print axioms spot_parallel
#print axioms horizontal_inj
#print axioms horizontal_continuous
#print axioms Still.line
#print axioms Still.at_zero_height

end YMCS.Marked.InfiniteBox.Elementary
