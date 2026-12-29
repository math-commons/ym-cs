import RealBridge
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexOrder ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison
noncomputable section
variable {M N : Shape} {l : ℕ+} {Y : Laws M} {W : Laws N}
    {s h β τ t r A B F c S : ℝ} {U V : Field M} {k : ℤ}
open Cells
variable {J : Laws (fine l M)} {D : Window l M}

variable {K H T C L δ q d : ℝ} {w : ℕ → ℝ} {R : ℕ}
    {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
variable {G : Field M → Triple} {I : Field (fine l M)}

variable (e : Bridge J D P Q τ t B K H)

theorem at_identity {z : Triple} (m : Measured J D P τ t δ 1 1 z) :
    Reading J D τ t δ 1 1 z.a := by
  apply Measured.reading (g := 1)
  rw [show rotate (1:Frames M) 1 = 1 by ext; simp [rotate]]
  exact m

/-- The flat lift follows from the real stationary action alone. -/
theorem Bridge.flat (b : 0 < B)
    (z : ∀ U, J.live U → P U ≤ 0 → energy U = 0)
    (pure : ∀ V, energy V = 0 → Q V ≤ 0)
    (chart : ∀ V : Field M, energy V = 0 → ∃ g, rotate g V ∈ e.region) :
    FlatLog J D τ t e.δ (H/4) B := by
  refine ⟨(e.G 1).a,at_identity e.start,fun V h => ?_⟩
  obtain ⟨g,v⟩ := chart V h
  have a := e.physical _ v
  have q := (e.decreasing _ v).trans ((e.frames _ _ v).trans_le (pure _ h))
  refine ⟨_,_,z _ a.live q,a.reading,e.high.flat (e.small _ v) ((energy_rotated _ _).trans h) ?_ b⟩
  linarith only [e.rem]

def Proper (Y : Laws M) (Q : Field M → ℝ) (d : ℝ) :=
  (∀ U, Y.live U → Q U ≤ 0 → energy U = 0) ∧
  (∀ U, Y.live U → Q U ≤ d*energy U)

theorem proper_start (M : Shape) (β : ℝ) (k : ℤ) (b : 1 ≤ d) :
    Proper (Laws.start M β k) energy d :=
  ⟨fun _ _ h => le_antisymm h (energy_nonneg _),
    fun _ _ => le_mul_of_one_le_left (energy_nonneg _) b⟩

end
end YMCS.Torus.Vacuum.Forest
