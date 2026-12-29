import InertiaWeights

/-!
# A single word with slow decay above the stationary sector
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

def WeightTest (A : CommonTime.Flow E) (φ : StateWord → E) (μ : ℝ) :=
  ∀ x, weight A (φ x) 1 ≤ exp (-μ)^2 * weight A (φ x) 0

lemma WeightTest.iterate (g : Theory l A φ) (a : WeightTest A φ μ) (x : StateWord) (n : ℕ) :
    weight A (φ x) n ≤ exp (-(n:ℝ)*μ)^2 * weight A (φ x) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p := a (advance x n)
    rw [weight_shift g,weight_shift g,add_zero] at p
    refine p.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_)
    rw [← mul_assoc,← mul_pow,← exp_add,Nat.cast_succ]
    ring_nf

theorem WeightTest.decay (s : Scalar l r) (g : Theory l A φ) (a : WeightTest A φ μ) :
    Decay l μ := by
  apply Sparse.decay s
  intro w
  refine ⟨max (weight A (φ (word w)) 0) 1,one_pos.trans_le (le_max_right _ _),?_⟩
  apply Frequently.of_forall
  intro n
  rw [weight_drop g]
  have p : 0 ≤ weight A (φ (word w)) (n+1) := sq_nonneg _
  exact (sub_le_self _ p).trans
    ((a.iterate g _ n).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)))

theorem weight_iff (s : Scalar l r) (g : Theory l A φ) (v : 0 < μ) :
    WeightTest A φ μ ↔ Gap A μ := by
  refine ⟨fun a => (g.gap μ v).mpr (a.decay s g),fun q x => ?_⟩
  have h := q _ (vac_rest A (φ x)) 1
  rw [map_sub,vac_fixed] at h
  rw [weight,weight,Nat.cast_zero,A.start,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using h) 2

#print axioms WeightTest.iterate
#print axioms WeightTest.decay
#print axioms weight_iff

end YMCS.Marked.InfiniteBox.Inertia
