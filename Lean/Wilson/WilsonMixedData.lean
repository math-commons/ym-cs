import WilsonMixedDifference
/-!
# A family of intrinsically normalized Wilson data on the same refining grids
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


def MixedData (N : I → Shape) (b : I → ℝ) (k : ℕ)
    (C : ∀ i, ℕ → Spatial (N i)) (θ : ℝ) (f : Filter I) : Prop :=
  ∀ p, OpenData N b k (fun i => C i p) θ f

def mix (N : I → Shape) (b : I → ℝ) (k : ℕ)
    (C : ∀ i, ℕ → Spatial (N i)) (p q : ℕ) (i : I) (u : ℤ) :=
  across (b i) k (C i p) (C i q) u

theorem MixedData.pull (h : MixedData N₁ b k C θ f) (w : Tendsto φ g f) :
    MixedData (N₁ ∘ φ) (b ∘ φ) k (fun j => C (φ j)) θ g :=
  fun p => (h p).pull w

theorem mixed_abs {u : ℤ} {M : ℝ} {D : ℕ → Spatial N}
    (e : EvenBox N) (r : 1 ≤ β)
    (g : shapeMean β k (D p).toContour ≠ 0)
    (h : shapeMean β k (D q).toContour ≠ 0)
    (a : 0 ≤ u) (d : u < (N 2).val)
    (s : normAt β k (D p) u ≤ M) (t : normAt β k (D q) u ≤ M) :
    ‖across β k (D p) (D q) u‖ ≤ M := by
  have m := mixedBound e r D g h a d
  have y := zero_le_one.trans (normAt_floor (D p) e r g a d)
  have z := zero_le_one.trans (normAt_floor (D q) e r h a d)
  have l := mul_le_mul s t z (y.trans s)
  exact le_of_sq_le_sq ((m.trans l).trans_eq (sq M).symm) (y.trans s)

theorem MixedData.bound (h : MixedData N₁ b k C θ f)
    (p q : ℕ) (a : Near (span N₁) f x t) (v : t ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ i in f, ‖mix N₁ b k C p q i (x i)‖ ≤ modulus θ (pad t) := by
  obtain ⟨d,l,r⟩ := padding v
  filter_upwards [(h p).legal,(h q).legal,(h p).prices.cool,(h q).prices.cool,
    a.band (δ:=pad t) (by linarith) (by linarith)] with i α β c w u
  have z := u.bounds c.period d
  exact mixed_abs α.1 α.2.1 α.2.2 β.2.2 z.1.le z.2 (c.bounded d u) (w.bounded d u)

#print axioms MixedData
#print axioms mix
#print axioms MixedData.pull
#print axioms mixed_abs
#print axioms MixedData.bound
end YMCS.Torus.WilsonLoop.Profile
