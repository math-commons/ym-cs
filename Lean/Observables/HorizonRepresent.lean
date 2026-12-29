import HorizonPair

/-!
# Represent the two-cluster moment as a matrix coefficient in any orientation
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

def Picture (U : Period → E →L[ℂ] E) (A : CommonTime.Flow E) (l : ℕ) (P : Plan m) (D : Plan n) (k : Axis) :=
  ∃ (σ : Axis ≃ Axis) (x y : E) (b : ℝ) (c : ℂ),
    σ 2 = k ∧ ‖c‖ = 1 ∧ ∀ (u : Period) (e : b ≤ u k),
      Function.Injective (joined P D u).pos ∧ corr l P D u = c * ⟪y,A.T ⟨u k-b,sub_nonneg.mpr e⟩ (U (u ∘ σ) x)⟫_ℂ

lemma joined_shift (l : ℕ) (u : Period) (B : ℝ) (a : Upper (move P B))
    (b : Upper (reflect (move D (-B)))) (e : 2*B ≤ u 2) :
    Function.Injective (joined P D u).pos ∧ corr l P D u =
      plane l (pair (move (shift (move P B) (flat u)) (u 2-2*B)) (reflect (move D (-B)))) := by
  let X : StateWord := ⟨m,_,a⟩
  have i : Function.Injective (shift (joined P D u) (clock (-B))).pos := by
    rw [past_future]
    exact pair_inj ((travel X u).upper.move_upper _ (sub_nonneg.mpr e)) b
  have j : Function.Injective (joined P D u).pos := fun _ _ z => i (congrArg
    (fun v : Period => v+clock (-B)) z)
  exact ⟨j,(plane_translate l j (clock (-B))).trans (congrArg (plane l) (past_future P D u B))⟩

theorem time_picture (h : Action φ U) (g : Theory l A φ) (a : Function.Injective P.pos)
    (d : Function.Injective D.pos) : Picture U A l P D 2 := by
  obtain ⟨B,_,v,w⟩ := buffer a d
  let X : StateWord := ⟨m,_,v⟩
  let Y : StateWord := ⟨n,_,w⟩
  have z := FiniteRead.parity_unit Y
  have c : InfiniteBox.sign Y.data ≠ 0 := norm_ne_zero_iff.mp (by rw [z];norm_num)
  refine ⟨Equiv.refl _,φ X,φ Y,2*B,(InfiniteBox.sign Y.data)⁻¹,rfl,by rw [norm_inv,z,inv_one],?_⟩
  intro u e
  refine ⟨(joined_shift l u B v w e).1,?_⟩
  rw [h.2,g.shifts.2,g.products.inner,kernel,gram,inv_mul_cancel_left₀ c]
  exact (joined_shift l u B v w e).2

#print axioms joined_shift
#print axioms time_picture

end YMCS.Marked.InfiniteBox.Space
