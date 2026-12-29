import WilsonMixedSwap
/-!
# Every centered mixed Hankel matrix is reflection positive
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

variable {θ δ t s : ℝ} {I J : Type} {f : Filter I} {g : Filter J}
    {S : I → ℕ} {v : I → ℤ → ℝ} {x y : I → ℤ} {φ : J → I}

open Time YMCS.Marked
variable {N₁ : I → Shape} {b : I → ℝ} {C : ∀ i, ℕ → Spatial (N₁ i)}
    {p q : ℕ} {A : Type} [Fintype A] {G : ℝ → ℂ}

variable (h : MixedData N₁ b k C θ f) {W : ℕ → ℕ → ℝ → ℂ} [NeBot f]

variable (r : AllMixed N₁ b k C f W)


def JointPositive (W : ℕ → ℕ → ℝ → ℂ) : Prop :=
  ∀ {A : Type} [Fintype A] (L : A → ℕ) (z : A → ℝ),
    (∀ i, z i ∈ Set.Ioo 0 (1/2)) →
    LinkRP.formPositive (fun i j => W (L i) (L j) (z i+z j) - 1)

include h r

theorem AllMixed.centered : JointPositive W := by
  intro A _ L z g
  let y := fun i a => slotAt (span N₁) (z a) i
  have m : ∀ᶠ i in f, ∀ a, 0 ≤ y i a ∧ y i a + y i a < (N₁ i 2).val :=
    eventually_all.mpr fun a => (h (L a)).prices.early (g a)
  have u : ∀ᶠ i in f, ∀ a, shapeMean (b i) k (C i (L a)).toContour ≠ 0 :=
    eventually_all.mpr fun a => (h (L a)).legal.mono (fun _ v => v.2.2)
  refine Time.Grid.closed_form (f:=f)
    (A:=fun i a c => mix N₁ b k C (L a) (L c) i (y i a+y i c) - 1) ?_ ?_
  · filter_upwards [m,u,(h 0).legal] with i s v f₀
    have w := center (mixedVacuum f₀.1 f₀.2.1 (C i) L (y i) (Or.inl rfl) s v)
    simpa only [add_zero,mix] using w
  intro a c
  have d : z a+z c ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨add_pos (g a).1 (g c).1,by linarith only [(g a).2,(g c).2]⟩
  exact (r (L a) (L c) _ d _
    (((h 0).prices.samples _).plus ((h 0).prices.samples _))).sub_const _

theorem AllMixed.turn (p q : ℕ) (u : t ∈ Set.Ioo (0:ℝ) 1) :
    W p q (1-t) = W q p t := by
  have a := (h 0).prices.samples t
  have s := a.turn (h 0).prices.grows
  have v : 1-t ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr u.2,sub_lt_self _ u.1⟩
  refine tendsto_nhds_unique ((r p q _ v _ s).congr ?_) (r q p _ u _ a)
  intro i
  exact across_turn (C i) p q _

theorem AllMixed.hermitian (p q : ℕ) (u : t ∈ Set.Ioo (0:ℝ) 1) :
    W q p t = conj (W p q t) := by
  let z := fun _ : Fin 2 => t/2
  have y : ∀ i, z i ∈ Set.Ioo (0:ℝ) (1/2) :=
    fun _ => ⟨by dsimp [z]; linarith [u.1],by dsimp [z]; linarith [u.2]⟩
  have e := LinkRP.adjoint_entry (r.centered h ![p,q] z y) 0 1
  simpa [z,add_halves] using e

#print axioms JointPositive
#print axioms AllMixed.centered
#print axioms AllMixed.turn
#print axioms AllMixed.hermitian
end YMCS.Torus.WilsonLoop.Profile
