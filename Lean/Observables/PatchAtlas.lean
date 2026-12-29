import PatchSuffix

/-!
# The simultaneous chart and its uniform unit bound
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


structure SuffixCharts (p : Setup l τ k) (Y : Field M → ℝ) (β : ℝ)
    (T : Field N → Field M) (d : ℕ) (X : Atlas l N) (V : Views l N) : Prop where
  read : ∀ i ≤ d, StageRead p (atlasStage l N X i) (V i)
  fine : ∀ i ≤ d, ∃ S, Suffix p Y β T d i S ∧ InFrame p S (V i)

lemma cut_at (g : SingleChart p.t) (h : Arc p Y₀ β₀ T d₁) (i : ℕ) (a : i ≤ d₁) :
    ∃ (X : Axis → Links (Cells.fine (dilation l i) N) (Series (AngleSlot N)))
      (V : Field N → AngleSlot (Cells.fine (dilation l i) N) → ℝ),
      UnitBound p (dilation l i) N X ∧
      (∀ r x j, FieldSeries p.t p.c (angleEntry V r x j) (X r x j)) ∧
      ∃ S, Suffix p Y₀ β₀ T d₁ i S ∧ InFrame p S V := by
  obtain ⟨S,s⟩ := suffix h i a
  have s₁ := s
  obtain ⟨Z,Q,path,_⟩ := s₁
  obtain ⟨X,b,r⟩ := path.analytic
  obtain ⟨V,v,e⟩ := fields_from_rows g r
  exact ⟨X,V,b,e,S,s,v⟩

theorem all_cuts (g : SingleChart p.t) (h : Arc p Y₀ β₀ T d₁) :
    ∃ X V, SuffixCharts p Y₀ β₀ T d₁ X V := by
  choose! X V b e t using cut_at g h
  refine ⟨X,V,fun i a => ?_,t⟩
  obtain ⟨S,_,q⟩ := t i a
  exact ⟨b i a,q.stays,e i a⟩

lemma SuffixCharts.last (z : SuffixCharts p Y₂ β₀ T₂ d₁ L₀ V₂) :
    InFrame p T₂ (V₂ d₁) := by
  obtain ⟨S,m,h⟩ := z.fine _ le_rfl
  rw [suffix_end m]
  exact h

theorem SuffixCharts.flat (z : SuffixCharts p Y₀ β₀ T d₁ L₀ V₂)
    {i : ℕ} (a : i ≤ d₁) {U : Field N} (u : InPatch p U) (e : Equivalent 1 U) :
    IsFlat (view p (V₂ i) U) := by
  obtain ⟨S,⟨Z,Q,r,_⟩,f⟩ := z.fine i a
  exact LocalLift.flat (frame_join (preserves_vacuum r u e) (f.matchAt U u))

#print axioms cut_at
#print axioms all_cuts
#print axioms SuffixCharts.last
#print axioms SuffixCharts.flat

end YMCS.Marked.XJ.Match.Compatible.LocalLift
