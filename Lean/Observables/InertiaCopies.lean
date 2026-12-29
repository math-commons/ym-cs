import InertiaRows

/-!
# Failure at a proposed rate yields arbitrarily many positive directions from one rational word
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Inertia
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

open Space Mass
variable {L₀ L₁ : TableOf m} {δ : ℝ} {W : Fin m → StateWord}

variable [CompleteSpace E]

lemma rational_excess (s : Scalar l r) (g : Theory l A φ) (v : 0 < μ) (h : ¬ Gap A μ) :
    ∃ w : Trial, exp (-μ)^2 * weight A (φ (word w)) 0 < weight A (φ (word w)) 1 := by
  by_contra! b
  apply h
  apply (g.gap μ v).mpr
  apply Sparse.decay s
  intro w
  let x := word w
  have e (n : ℕ) : weight A (φ x) n ≤ exp (-(n:ℝ)*μ)^2 * weight A (φ x) 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨u,y⟩ := rational_shift w n
      have p := b u
      rw [y,weight_shift g,weight_shift g,add_zero] at p
      refine p.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_)
      rw [← mul_assoc,← mul_pow,← exp_add,Nat.cast_succ]
      ring_nf
  refine ⟨max (weight A (φ x) 0) 1,one_pos.trans_le (le_max_right _ _),?_⟩
  apply Frequently.of_forall
  intro n
  rw [weight_drop g]
  have p : 0 ≤ weight A (φ x) (n+1) := sq_nonneg _
  exact (sub_le_self _ p).trans
    ((e n).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)))

def Rows (l : ℕ) (μ : ℝ) :=
  ∃ w : Trial, ∀ m : ℕ, ∀ᶠ n in atTop, Test l μ (row m (word w) n)

theorem all_rows (s : Scalar l r) (g : Theory l A φ) (v : 0 < μ) (p : ¬ Gap A μ) :
    Rows l μ := by
  obtain ⟨U,h⟩ := action g.products
  obtain ⟨w,e⟩ := rational_excess s g v p
  refine ⟨w,fun m => ?_⟩
  exact (strict_spread (vacuumPart A (φ (word w))) m v e).stable (δ₀:=fun _ => 0)
    (X₁:=fun n => atShift l (row m (word w) n) 0)
    (X₂:=fun n => atShift l (row m (word w) n) 1)
    tendsto_const_nhds (row_limit s h g _ 0) (row_limit s h g _ 1)

omit [CompleteSpace E] in
lemma Rows.every (s : Scalar l r) (a : Rows l μ) (m : ℕ) : Witness l m μ := by
  obtain ⟨w,e⟩ := a
  obtain ⟨n,t⟩ := (e m).exists
  exact t.rational s

#print axioms rational_excess
#print axioms all_rows
#print axioms Rows.every

end YMCS.Marked.InfiniteBox.Inertia
