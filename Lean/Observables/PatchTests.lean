import PatchInstall

/-!
# An adjacent plaquette criterion for the fixed-torus continuum limit
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {α : Type} {m n q : ℕ} {i j : Color}

variable {R : Family p α} {f g : Scalars R} {A B C D : Blocks R} {U V W Z : Spins R}

variable {K L : Spins R}

variable {G : α → Shape}

variable {x y z : Points G} {P : Fields R G} {b c : Dir}

variable {s t w : List Dir}

variable {ι : Type} [Fintype ι] {z₁ : ι → ℂ} {F₁ : ι → Spins R}

variable {x₁ : Points (nextGrid l G)} {P₁ : Fields R (nextGrid l G)}

variable {a₀ : ℝ}

variable {h : 4 ≤ l.val}

open scoped NNReal YMCS.AbsoluteSeries
variable {M : Shape} {x₀ : Site M} {r : ℝ} {hr : 0 ≤ r}
variable {d₀ z₀ : Series (AngleSlot M)}

variable {E : Angles R G}

variable {N : Shape} {d₁ : ℕ} {C₀ a₁ : ℝ}
variable {T : Field N → Field M} {J : Field N → AngleSlot M → ℝ}
variable {v₀ : Axis → ℝ}

open YMCS.Torus.Prediction

variable {J₁ : Field N → AngleSlot (Cells.fine (dilation l d₁) N) → ℝ}
variable {X₁ : Axis → Links (Cells.fine (dilation l d₁) N) (Series (AngleSlot N))}


theorem LateRows.intervals (v : LateRows p C₀ a₁) (c : 0 < C₀) (a : 0 < a₁)
    (h : 4 ≤ l.val) : LongIntervals p := by
  obtain ⟨E,b,u⟩ := v.pick c h
  have r : RegularPatch (fineMark p a₁) E := by
    constructor
    · rintro y ⟨D,w⟩ i j
      exact ⟨reach p D*C₀,mul_pos (reach_pos ..) c,u.mono fun z q => q.angle (w z) j i⟩
    · intro i j k
      refine ⟨reach p 0*C₀,mul_pos (reach_pos ..) c,?_⟩
      filter_upwards [u] with z g
      obtain ⟨Z,e,t⟩ := g.curl k i j
      refine ⟨Z,e,fun x y s => ?_⟩
      rw [t x y s]
      simp only [turnEntry,angleEntry,curlAt,Pi.sub_apply,Pi.add_apply,Complex.ofReal_sub,
        Complex.ofReal_add,rowAt]
      rfl
    · rintro y ⟨D,w⟩ i j k m
      let B := max D 0
      have t : 0 ≤ B := le_max_right _ _
      have z := reach_pos p (4*(B+1))
      have f : 0 < changeFee p B := by unfold changeFee;positivity
      exact ⟨changeFee p B*C₀,mul_pos f c,u.mono fun x q =>
        q.diff ((w x).trans (le_max_left _ _)) i j k m⟩
  obtain ⟨D,e⟩ := patch_late E b r
  exact ⟨C₀,D,a₁,a,v.links,e⟩

def RowTests (p : Setup l τ k) := ∃ C a, 0 < C ∧ 0 < a ∧ LateRows p C a

theorem RowTests.intervals (v : RowTests p) (h : 4 ≤ l.val) : LongIntervals p := by
  obtain ⟨C,a,c,w,u⟩ := v
  exact u.intervals c w h

theorem row_construction (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l m : ℕ+, Odd l.val → Odd m.val → 32 ≤ l.val → 32 ≤ m.val →
      L < l.val → L < m.val → Nat.Coprime l.val m.val → ∀ k : ℤ,
      ∀ P Q : ℝ → ℝ → Prop, NearZero P → NearZero Q →
      ∃ (p : Setup l τ k.natAbs) (q : Setup m τ k.natAbs),
      P p.s₂.r p.t ∧ Q q.s₂.r q.t ∧
      (RowTests p → RowTests q →
      ∀ {g R : ℝ}, 0 < g → 0 < R → FixedTorusLimit g k R) := by
  obtain ⟨L,t⟩ := long_construction ht
  refine ⟨L,?_⟩
  intro l m x y a b e f s k P Q c d
  obtain ⟨p,q,r₁,r₂,w⟩ := t l m x y a b e f s k P Q c d
  exact ⟨p,q,r₁,r₂,fun u z => w (u.intervals (by omega)) (z.intervals (by omega))⟩

#print axioms LateRows.intervals
#print axioms RowTests.intervals
#print axioms row_construction

end YMCS.Marked.XJ.Match.Compatible.LocalLift
