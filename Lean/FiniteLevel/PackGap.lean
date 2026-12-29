import PackTurn
/-!
# A mixed clover excitation from two changes of reflection direction
-/
set_option autoImplicit false
noncomputable section
open Filter Real Finset
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Packing
variable {α : Type} {U : Filter α} {P C K : ℝ} {D : α → ℝ} {H Y : ℕ → α → ℝ}
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight

variable {l r n : ℕ} {c : Free.Span} {d g : α → ℝ}

/-- Bounded singleton octet relative to the pair scale, with no claim on
the leading coefficient or a lower power law. -/
def SourceBound (U : Filter α) (l : ℕ) (c : Free.Span) (d g : α → ℝ) (K : ℝ) :=
  0 < K ∧ ∀ᶠ x in U, 0 < d x ∧ d x < c.size/2 ∧ 0 < g x ∧
    Eight.source l c (probe01 (d x)) ≤ K*g x

def Lift (U : Filter α) (l : ℕ) (d g : α → ℝ) (Z : ℕ → α → ℝ) (n : ℕ) :=
  ∃ (X Y : ℕ → α → ℝ) (B : α → ℝ),
    Passage U Z X Y B (fun x => pairView l (probe01 (d x)) (2*n) / g x)

theorem Lift.win [U.NeBot] (v : SourceBound U l c d g K)
    (p : Lift U l d g H n) (a : Tendsto (H 0) U (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < c.size/2 ∧
      1/(2*K) * Eight.source l c (probe01 δ) < pairView l (probe01 δ) (2*n) := by
  obtain ⟨X,Y,B,h⟩ := p
  have m := (h.limit a).eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))
  obtain ⟨x,⟨u,w,r,s⟩,z⟩ := (v.2.and m).exists
  have t : 0 < K := v.1
  refine ⟨d x,u,w,?_⟩
  calc
    _ ≤ 1/(2*K) * (K*g x) := mul_le_mul_of_nonneg_left s (by positivity)
    _ = (1:ℝ)/2 * g x := by field_simp
    _ < _ := (lt_div_iff₀ r).mp z

theorem ratio01 [U.NeBot] (v : SourceBound U l c d g K)
    (p : ∃ᶠ n in atTop, Lift U l d g H n) (a : Tendsto (H 0) U (𝓝 0)) :
    Ratio01 l c := by
  have t := v.1
  exact ⟨1/(2*K),by positivity,p.mono fun _ q => q.win v a⟩

theorem gap [U.NeBot] (v : SourceBound U l c d g K)
    (p : ∃ᶠ n in atTop, Lift U l d g H n) (a : Tendsto (H 0) U (𝓝 0))
    (s : ThermalBound.Scalar l r) : FiveBox.GapAt l r := by
  have y := ratio_signal s (ratio01 v p a)
  exact ⟨s,construct s,y,Mass.gap_pos s y,(Mass.threshold s y).mpr le_rfl⟩

theorem at_level [U.NeBot] (v : SourceBound U l c d g K)
    (p : ∃ᶠ n in atTop, Lift U l d g H n) (a : Tendsto (H 0) U (𝓝 0))
    (o : 0 < l) {b : ℝ} (q : 1/((↑(2*l:ℕ):ℝ)+1) < b)
    (w : FiveBox.Wall.frequentWalls l b) : FiveBox.GapAt l (2*l) :=
  gap v p a ((FiveBox.Wall.sharp_wall (by positivity : 0 < 2*l)).mp ⟨b,q,w⟩)

#print axioms Lift.win
#print axioms ratio01
#print axioms gap
#print axioms at_level
end YMCS.Marked.FiniteLevel.Packing
