import PackFolds
/-!
# Transfer reflected smallness from one coordinate direction to another
-/
set_option autoImplicit false
noncomputable section
open Filter Real Finset
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Packing
variable {α : Type} {U : Filter α} {P C K : ℝ} {D : α → ℝ} {H Y : ℕ → α → ℝ}

/-- One shorter box and arbitrarily many translates. P is the partition ratio,
C a bound on the short-box entries, H the previous direction's norms. -/
def Turn (U : Filter α) (H : ℕ → α → ℝ) (D : α → ℝ) :=
  ∃ P C : ℝ, 0 ≤ P ∧ 0 ≤ C ∧
    ∀ m : ℕ, 0 < m → ∃ (k : ℕ) (V W : α → Fin m → Fin m → ℂ),
    ∀ᶠ x in U, 0 ≤ D x ∧ (∀ i, W x i i = D x) ∧
      (∀ i j, ‖V x i j‖ ≤ C) ∧ permits P (V x) (W x) ∧
      ∀ i j, i ≠ j → ‖W x i j‖ ≤ H k x

theorem Turn.vanish (w : Turn U H D) (t : Decays U H) :
    Tendsto D U (𝓝 0) := by
  obtain ⟨P,C,p,c,w⟩ := w
  apply Many.vanish _ (mul_nonneg p c)
  apply of_short p
  intro m o
  obtain ⟨k,V,W,q⟩ := w m o
  refine ⟨V,W,?_,?_⟩
  · filter_upwards [q] with x a
    exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩
  intro i j b
  refine squeeze_zero_norm' ?_ (t k)
  filter_upwards [q] with x a
  exact a.2.2.2.2 i j b

theorem Decays.turn (t : Decays U H) (h : ∀ i, Turn U H (Y i)) :
    Decays U Y := fun i => (h i).vanish t

/-- Z contains the original axial norms and X their padded values. Y holds
the first transverse norms. The last extension uses the remaining axis. -/
structure Passage (U : Filter α) (Z X Y : ℕ → α → ℝ) (B : α → ℝ) (D : α → ℝ) : Prop where
  time : Folds U Z
  longer : ∀ i, Controlled U (Z i) (X i)
  transverse : ∀ i, Turn U X (Y i)
  finalStep : ∃ A : ℕ → α → ℝ, (∀ i, Controlled U (Y i) (A i)) ∧ Turn U A B
  readout : ∃ C : ℝ, ∀ᶠ x in U, (D x - 1)^2 ≤ C * B x

theorem Passage.limit {Z X Y : ℕ → α → ℝ} {B : α → ℝ}
    (q : Passage U Z X Y B D) (a : Tendsto (Z 0) U (𝓝 0)) :
    Tendsto D U (𝓝 1) := by
  have x := (q.time.all a).padded q.longer
  have y := x.turn q.transverse
  obtain ⟨A,p,b⟩ := q.finalStep
  have v := b.vanish (y.padded p)
  obtain ⟨C,z⟩ := q.readout
  have t : Tendsto (fun i => D i - 1) U (𝓝 0) :=
    of_square z (by simpa using v.const_mul C)
  simpa using t.add_const 1

#print axioms Turn.vanish
#print axioms Decays.turn
#print axioms Passage.limit
end YMCS.Marked.FiniteLevel.Packing
