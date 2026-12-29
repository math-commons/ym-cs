import ThreeMassSparse

/-!
# The exact gap test uses the reflected word at zero, two and four units
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Mass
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

lemma rational_shift (q : Trial) (n : ℕ) : ∃ y : Trial, word y = advance (word q) n := by
  let x : Data := ⟨q.val.1,q.val.2.1,fun j k => q.val.2.2 j k + if k = 2 then (n:ℚ) else 0⟩
  have t : datum x = move (datum q.val) (n:ℝ≥0) := by
    refine congrArg (Plan.mk _) (funext fun j => funext fun k => ?_)
    by_cases b : k = 2 <;> simp [x,realSites,clock,datum,b]
  have p : Upper (datum x) := t.symm ▸ q.property.move_upper _ (n:ℝ≥0).2
  refine ⟨⟨x,p⟩,?_⟩
  exact StateWord.mk.injEq _ _ _ _ _ _ |>.mpr ⟨rfl,heq_of_eq t⟩

def Three (l : ℕ) (μ : ℝ) :=
  ∀ w : Trial, slope l (word w) 1 ≤ exp (-μ)^2*slope l (word w) 0

lemma Three.steps (s : Scalar l r) (a : Three l μ) (w : Trial) (n : ℕ) :
    slope l (word w) n ≤ exp (-(n:ℝ)*μ)^2*slope l (word w) 0 := by
  obtain ⟨_,_,B,y,i,c,G,ψ,g⟩ := construct s
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨u,b⟩ := rational_shift w n
    have p := a u
    rw [b,slope_shift g,slope_shift g,add_zero] at p
    refine p.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_)
    rw [← mul_assoc,← mul_pow,← exp_add,Nat.cast_succ]
    ring_nf

theorem Three.decay (s : Scalar l r) (h : Three l μ) : Decay l μ := by
  apply Sparse.decay s
  intro w
  exact ⟨max (slope l (word w) 0) 1,one_pos.trans_le (le_max_right _ _),
    Frequently.of_forall fun j =>
      (h.steps s w j).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))⟩

lemma slope_curve (g : Theory l A φ) (x : StateWord) (p : 0 < slope l x 0) :
    Curve (slope l x) := by
  rw [slope_orbit g] at p ⊢
  rw [orbit,Nat.cast_zero,A.start,A.start] at p
  exact orbit_curve g _ _ p

lemma slope_nonneg (g : Theory l A φ) (x : StateWord) (n : ℕ) : 0 ≤ slope l x n := by
  rw [slope_orbit g]
  exact form_nn A _ _

lemma slope_zero (g : Theory l A φ) (x : StateWord) (p : slope l x 0 ≤ 0) (n : ℕ) :
    slope l x n = 0 := by
  have t := p.antisymm (slope_nonneg g x 0)
  rw [slope_orbit g,orbit,Nat.cast_zero,A.start,A.start] at t
  have v := ((form_zero ..).mp t).1
  rw [slope_orbit g,orbit,v,map_zero]
  exact t

theorem three_iff (s : Scalar l r) (v : 0 < μ) : Three l μ ↔ Decay l μ := by
  refine ⟨Three.decay s,fun d w => ?_⟩
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  rcases lt_or_ge 0 (slope l (word w) 0) with p|p
  · have a := slope_curve g _ p
    exact (a.step 0).mp (a.all (slope_bound g ((g.gap _ v).mpr d) _) 0)
  rw [slope_zero g _ p 1,slope_zero g _ p 0,mul_zero]

#print axioms rational_shift
#print axioms Three.steps
#print axioms Three.decay
#print axioms slope_curve
#print axioms slope_nonneg
#print axioms slope_zero
#print axioms three_iff

end YMCS.Marked.InfiniteBox.Mass
