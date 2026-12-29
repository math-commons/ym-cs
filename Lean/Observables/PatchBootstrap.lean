import PatchScales

/-!
# Testing only the link budget and consecutive curvature extensions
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


structure ExtensionTest (p : Setup l τ k) (C K : ℝ) (d : ℕ)
    (J : Field N → AngleSlot (Cells.fine (dilation l d) N) → ℝ)
    (X : Atlas l N) : Prop where
  reads : ∀ a x i, FieldSeries p.t p.c (angleEntry J a x i) (X d a x i)
  lifts : Cascade p.s₂.disk.data.pos l C K (p.t/2) d (atlasStage l N X)
  first : ∀ i j a b x u, ∃ Z,
    FirstTest p.s₂.disk.data.pos C K (p.t/2) (atlasStage l N X) d (rowCost p d N x) Z ∧
    FieldSeries p.t p.c (fun U => loopEntry p J i j a b (x + Prediction.d _ u) U -
      loopEntry p J i j a b x U) Z

def totalPrice (p : Setup l τ k) (C K : ℝ) :=
  C*expense p.s₂.r C K + (C + K*Ward.Path.price p.s₂.r C*expense p.s₂.r C K)

lemma extension_cost (p : Setup l τ k) (c : 1 ≤ C₀) (u : 0 ≤ K₀) :
    C₀ ≤ C₀*expense p.s₂.r C₀ K₀ ∧
    C₀*expense p.s₂.r C₀ K₀ ≤ totalPrice p C₀ K₀ ∧
    C₀ + K₀*Ward.Path.price p.s₂.r C₀*expense p.s₂.r C₀ K₀ ≤ totalPrice p C₀ K₀ := by
  have f := expense_big p.s₂.r C₀ u
  have z := price_nonneg p.s₂.r C₀
  exact ⟨le_mul_of_one_le_right (zero_le_one.trans c) f,
    le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left (by positivity)⟩

theorem ExtensionTest.rows (w : ExtensionTest p C₀ K₀ d₁ J₁ L₀)
    (c : 1 ≤ C₀) (u : 0 ≤ K₀) (e : 4 ≤ l.val) :
    SmoothRows p (totalPrice p C₀ K₀) d₁ J₁ (L₀ d₁) := by
  obtain ⟨r,s,t⟩ := extension_cost p c u
  have g := units_nonneg l d₁
  have hl : 2 ≤ l.val := by omega
  have z : p.t/2 ≠ 0 := (half_pos p.pos).ne'
  refine ⟨w.reads,?_,?_,?_⟩
  · intro a x i
    exact ((w.lifts.links _ le_rfl a x i).trans (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_right (r.trans s) g)
  · intro a x i j
    exact (w.lifts.curl c u z hl d₁ le_rfl a x i j).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s g) g)
  · intro i j a b x q
    obtain ⟨Z,v,w₁⟩ := w.first i j a b x q
    have h := w.lifts.difference c u z hl le_rfl v
    rw [atlas_scale] at h
    have f := expense_big p.s₂.r C₀ u
    have y := price_nonneg p.s₂.r C₀
    exact ⟨Z,(save e (zero_le_one.trans c) (by positivity) h).trans
      (mul_le_mul_of_nonneg_right t (pow_nonneg (step_pos ..).le _)),w₁⟩

def LateExtensions (p : Setup l τ k) (C K a : ℝ) :=
  ∀ᶠ d : ℕ in atTop, ∀ {N : Shape} {Y : Field (Cells.fine (dilation l d) N) → ℝ}
    {β : ℝ} {T : Field N → Field (Cells.fine (dilation l d) N)},
    Arc p Y β T d → a*l.val^d ≤ β → ∃ J X, InFrame p T J ∧ ExtensionTest p C K d J X

def Extensions (p : Setup l τ k) :=
  ∃ C K a, 1 ≤ C ∧ 0 ≤ K ∧ 0 < a ∧ LateExtensions p C K a

theorem Extensions.rows (e : 4 ≤ l.val) (h : Extensions p) : RowTests p := by
  obtain ⟨C,K,a,c,u,b,z⟩ := h
  obtain ⟨g,r,_⟩ := extension_cost p c u
  refine ⟨totalPrice p C K,a,one_pos.trans_le (c.trans (g.trans r)),b,?_⟩
  filter_upwards [z] with d y N Y β T path m
  obtain ⟨J,X,t,v⟩ := y path m
  exact ⟨J,_,t,v.rows c u e⟩

theorem extension_construction (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l m : ℕ+, Odd l.val → Odd m.val → 32 ≤ l.val → 32 ≤ m.val →
      L < l.val → L < m.val → Nat.Coprime l.val m.val → ∀ k : ℤ,
      ∀ P Q : ℝ → ℝ → Prop, NearZero P → NearZero Q →
      ∃ (p : Setup l τ k.natAbs) (q : Setup m τ k.natAbs),
      P p.s₂.r p.t ∧ Q q.s₂.r q.t ∧
      (Extensions p → Extensions q →
      ∀ {g R : ℝ}, 0 < g → 0 < R → FixedTorusLimit g k R) := by
  obtain ⟨L,t⟩ := row_construction ht
  refine ⟨L,?_⟩
  intro l m x y a b e f s k P Q c d
  obtain ⟨p,q,r₁,r₂,w⟩ := t l m x y a b e f s k P Q c d
  exact ⟨p,q,r₁,r₂,fun u z => w (u.rows (by omega)) (z.rows (by omega))⟩

#print axioms extension_cost
#print axioms ExtensionTest.rows
#print axioms Extensions.rows
#print axioms extension_construction

end YMCS.Marked.XJ.Match.Compatible.LocalLift
