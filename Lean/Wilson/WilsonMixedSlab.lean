import WilsonMixedPatch
/-!
# A common square-root continuity estimate for unequal square profiles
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

variable (h : MixedData N₁ b k C θ f) (p q : ℕ)


include h in
theorem MixedData.slab (a : Near (span N₁) f x t) (d : Near (span N₁) f y s)
    (u : t ∈ Set.Ioo (0:ℝ) 1)
    (m : ℕ) (g : 0 < m) (e : |s-t| < (pad t/m)/2) :
    ∀ᶠ i in f, ‖mix N₁ b k C p q i (x i) - mix N₁ b k C p q i (y i)‖^2 ≤
      (3*modulus θ (pad t)^2) / m := by
  have r := earlyPatch u g e
  let A := slotAt (span N₁) (t/2)
  let B := fun i => x i - A i
  let D := fun i => y i - A i
  have j : t/2 ∈ Set.Ioo (0:ℝ) (1/2) := ⟨by linarith [u.1],by linarith [u.2]⟩
  have o : Near (span N₁) f A (t/2) := (h p).prices.samples _
  have z : Near (span N₁) f B (t/2) := by
    simpa only [show t-t/2=t/2 by ring] using a.diff o
  have w : Near (span N₁) f D (s-t/2) := d.diff o
  have l := o.plus o
  have c := z.plus z
  have v := z.plus w
  rw [show t/2+t/2=t by ring] at l c
  rw [show t/2+(s-t/2)=s by ring] at v
  have r₁ := (h q).prices.slab c v r.room r.front r.back m g r.small
  have r₂ := (h q).prices.slab c (w.plus w) r.room r.front r.back m g r.large
  filter_upwards [(h p).legal,(h q).legal,(h p).prices.inside o j,
    (h q).prices.inside z j,(h q).prices.inside w r.early,
    (h p).prices.cool,r₁,r₂,l.band (δ:=pad t)
    (by linarith [r.room,r.front]) (by linarith [r.room,r.back])]
    with i α β aa bb dd co bc cc ab
  have s₀ := mixedDiff α.1 α.2.1 (C i) α.2.2 β.2.2 (A i) (B i) (D i) aa bb dd
  rw [show A i+B i=x i by dsimp [B]; omega,show A i+D i=y i by dsimp [D]; omega,
    add_comm (D i) (B i)] at s₀
  have y₀ := ab.bounds co.period r.room
  have y₁ := zero_le_one.trans (co.floor _ y₀.1.le y₀.2)
  have z₀ := patch_price y₁ (co.bounded r.room ab) s₀ bc cc
  exact z₀.trans_eq (by ring)

#print axioms MixedData.slab
end YMCS.Torus.WilsonLoop.Profile
