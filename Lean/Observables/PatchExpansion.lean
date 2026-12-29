import LinearBudget

/-!
# A continuum theorem from consecutive extensions of links and plaquettes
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

open YMCS.Ward.Curvature
variable {K₀ : ℝ}

variable {L₀ : Atlas l N}

variable {D₀ q₀ : ℝ}

structure Expansion (p : Setup l τ k) (C D q K : ℝ) (d : ℕ)
    (J : Field N → AngleSlot (Cells.fine (dilation l d) N) → ℝ)
    (X : Atlas l N) : Prop where
  reads : ∀ a x i, FieldSeries p.t p.c (angleEntry J a x i) (X d a x i)
  lifts : Pieces p.s₂.disk.data.pos l C D q K (p.t/2) d (atlasStage l N X)
  first : ∀ i j a b x u, ∃ Z,
    FirstTest p.s₂.disk.data.pos C K (p.t/2) (atlasStage l N X) d (rowCost p d N x) Z ∧
    FieldSeries p.t p.c (fun U => loopEntry p J i j a b (x + Prediction.d _ u) U -
      loopEntry p J i j a b x U) Z

def LateExpansion (p : Setup l τ k) (C D q K a : ℝ) :=
  ∀ᶠ d : ℕ in atTop, ∀ {N : Shape} {Y : Field (Cells.fine (dilation l d) N) → ℝ}
    {β : ℝ} {T : Field N → Field (Cells.fine (dilation l d) N)},
    Arc p Y β T d → a*l.val^d ≤ β → ∃ J X, InFrame p T J ∧ Expansion p C D q K d J X

def Expansions (p : Setup l τ k) :=
  ∃ C D q K a, 1 ≤ C ∧ 0 ≤ D ∧ 0 ≤ K ∧ 0 < a ∧ LateExpansion p C D q K a


theorem Expansion.test (v : Expansion p C₀ D₀ q₀ K₀ d₁ J₁ L₀)
    (hl : 2 ≤ l.val) (c : 0 ≤ C₀) (d : 0 ≤ D₀) :
    ExtensionTest p (linkFee C₀ D₀ q₀) K₀ d₁ J₁ L₀ := by
  refine ⟨v.reads,v.lifts.close hl c d,?_⟩
  intro i j a b x u
  obtain ⟨Z,f,h⟩ := v.first i j a b x u
  exact ⟨Z,raise_first f c D₀ q₀,h⟩

theorem Expansions.extensions (hl : 2 ≤ l.val) (h : Expansions p) : Extensions p := by
  obtain ⟨C,D,q,K,a,c,d,k,w,u⟩ := h
  have b := zero_le_one.trans c
  refine ⟨linkFee C D q,K,a,c.trans (link_fee_large b D q),k,w,?_⟩
  filter_upwards [u] with m t N Y β T path s
  obtain ⟨J,X,y,v⟩ := t path s
  exact ⟨J,X,y,v.test hl b d⟩

theorem expansion_construction (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l m : ℕ+, Odd l.val → Odd m.val → 32 ≤ l.val → 32 ≤ m.val →
      L < l.val → L < m.val → Nat.Coprime l.val m.val → ∀ k : ℤ,
      ∀ P Q : ℝ → ℝ → Prop, NearZero P → NearZero Q →
      ∃ (p : Setup l τ k.natAbs) (q : Setup m τ k.natAbs),
      P p.s₂.r p.t ∧ Q q.s₂.r q.t ∧
      (Expansions p → Expansions q →
      ∀ {g R : ℝ}, 0 < g → 0 < R → FixedTorusLimit g k R) := by
  obtain ⟨L,t⟩ := extension_construction ht
  refine ⟨L,?_⟩
  intro l m x y a b e f s k P Q c d
  obtain ⟨p,q,r₁,r₂,w⟩ := t l m x y a b e f s k P Q c d
  exact ⟨p,q,r₁,r₂,fun u z => w (u.extensions (by omega)) (z.extensions (by omega))⟩

#print axioms Expansion.test
#print axioms Expansions.extensions
#print axioms expansion_construction

end YMCS.Marked.XJ.Match.Compatible.LocalLift
