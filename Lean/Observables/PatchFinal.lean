import PatchLoops

/-!
# A sufficient criterion entirely in link readings and true plaquettes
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

variable {Y₀ : Field M → ℝ} {β₀ : ℝ}

open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {R₀ : ClassicalLift.Stage (AngleSlot N)} {W₀ : Weight (AngleSlot N →₀ ℕ)}
variable {V₀ : Field N → AngleSlot R₀.M → ℝ}
variable {g₀ : Field N → ℂ} {F₀ G₀ : Series (AngleSlot N)}

variable {R₁ : ℕ → ClassicalLift.Stage (AngleSlot N)}
variable {V₁ : ∀ i, Field N → AngleSlot (R₁ i).M → ℝ}
variable {d₂ : ℕ}

variable {V₂ : Views l N} {T₂ : Field N → Field (Cells.fine (dilation l d₁) N)}
variable {Y₂ : Field (Cells.fine (dilation l d₁) N) → ℝ}

open YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation


def LateLoopTests (p : Setup l τ k) :=
  ∃ C D q K a : ℝ, 1 ≤ C ∧ 0 ≤ D ∧ 0 ≤ K ∧ 0 < a ∧
    ∀ᶠ d : ℕ in atTop, ∀ {N : Shape} {Y : Field (Cells.fine (dilation l d) N) → ℝ}
      {β : ℝ} {T : Field N → Field (Cells.fine (dilation l d) N)},
      Arc p Y β T d → a*l.val^d ≤ β → ∃ (X : Atlas l N) (V : Views l N),
        InFrame p T (V d) ∧ LoopTests p (atlasStage l N X) V C D q K d

theorem LateLoopTests.extensions (hl : 2 ≤ l.val) (s : SingleChart p.t)
    (j : Narrow l p.t) (h : LateLoopTests p) : Extensions p := by
  obtain ⟨C,D,q,K,a,c,w,b,e,t⟩ := h
  have z := zero_le_one.trans c
  have g : C ≤ loopCost p C D q := (link_fee_large z ..).trans (le_max_left ..)
  refine ⟨_,K,a,c.trans g,b,e,?_⟩
  filter_upwards [t,eventually_gt_atTop 0] with m v d N Y β T path y
  obtain ⟨X,V,o,r⟩ := v path y
  have u := path.gate d
  refine ⟨V m,X,o,(r.1.read m le_rfl).entries,
    r.cascade u s j hl z w (fun i _ => atlas_scale l N X i),?_⟩
  intro i k a b x t
  obtain ⟨Z,⟨G,E,f,h,q⟩,v⟩ := r.1.variation u i k a b x t
  exact ⟨Z,⟨G,E,f,h.trans g,q⟩,v⟩

theorem loop_construction (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l m : ℕ+, Odd l.val → Odd m.val → 32 ≤ l.val → 32 ≤ m.val →
      L < l.val → L < m.val → Nat.Coprime l.val m.val → ∀ k : ℤ,
      ∀ P Q : ℝ → ℝ → Prop, NearZero P → NearZero Q →
      ∃ (p : Setup l τ k.natAbs) (q : Setup m τ k.natAbs),
      P p.s₂.r p.t ∧ Q q.s₂.r q.t ∧
      (LateLoopTests p → LateLoopTests q →
      ∀ {g R : ℝ}, 0 < g → 0 < R → FixedTorusLimit g k R) := by
  obtain ⟨L,t⟩ := extension_construction ht
  refine ⟨L,?_⟩
  intro l m x y a b e f s k P Q c d
  obtain ⟨p,q,⟨r₁,h₁,g₁⟩,⟨r₂,h₂,g₂⟩,w⟩ := t l m x y a b e f s k _ _
    (NearZero.both c (NearZero.both chart_choice (narrow_choice l)))
    (NearZero.both d (NearZero.both chart_choice (narrow_choice m)))
  exact ⟨p,q,r₁,r₂,fun u z => w (u.extensions (by omega) h₁ g₁)
    (z.extensions (by omega) h₂ g₂)⟩

#print axioms LateLoopTests.extensions
#print axioms loop_construction

end YMCS.Marked.XJ.Match.Compatible.LocalLift
