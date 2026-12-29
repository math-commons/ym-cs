import CapComparison
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}

namespace Combined
variable {j : ℤ} {C₁ : ℝ}

open TwoFields.Coarse (rawHigh highPrice trimRows)

namespace Axial
open TwoFields (Key toll Anchors)
open YMCS.Occurrence (power)
variable {s : Scale l m H} {I : Type} {p : I → Point (fine l M) 1}
  {G : TwoFields.Source l M I}

variable {z₀ : ℕ → Level} {book : Ledger z₀} {C₂ C₃ a : ℝ}
  {i j₀ : ℕ} {I₁ J₁ : Laws v.grid} {T' : Profile v.grid}

variable {bgt : Comparison.Budget}

variable {c : ℝ}

open Forest.Fold (roomier)
variable {test : RecordTest} {m₀ : ℕ}

variable {H₀ t₃ T₃ : ℝ}
open Forest.Fold (weights amplitude surcharge)

variable {p₀ : Comparison.Budget} {D₃ B₀ F₀ : ℝ}

open Forest (ph ph_mul ph_positive norm_ph ph_log ph_exp align aligned direction Sector)
open scoped ComplexOrder
variable {S₀ γ : ℝ}


lemma relative_read {Y : Laws (z₀ i).grid}
    (prices : book.Balanced s₂ t L₀ T₀ n) (hi : i ≤ n)
    (f : Expanded t a d k i (z₀ i) (book.rows i) (book.scalar i) Y)
    (res : Reserve t a b c r s₂ ε) (ha : a ≤ 1) (ad : a < d)
    (cap : Cap (z₀ i).grid k T₀ r t s₂.r S₀)
    {V : Field (z₀ i).grid} (v : Small r V) (j : energy V ≤ S₀)
    (h : |Real.log ‖determinant k V‖| ≤ H) (m : LawIndex) :
    ‖component Y m V‖ ≤ Real.exp ((H+1)+(book.collected i m).re-
      (book.collected i .signed).re) * ‖Y.a V‖ := by
  obtain ⟨u,e⟩ := res.room.field (small_mono v (by linarith only [res.room.width]))
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
  have hf : 0 < ∏ j ∈ range i, book.f j :=
    prod_pos fun _ hj => (prices.2 _ ((mem_range.mp hj).trans_le hi)).1
  apply compare_component
    (A := candidate i t (z₀ i).coupling (z₀ i).action (z₀ i).rows V)
    (x := fun o => sumAt (book.rows i o) (Forest.Fold.logAngles (t/2) V))
    hf h (fun o => cap.row res.room ha (prices.1 i hi o) v j)
  · intro o
    have x := (f o).1.2 _ (u.trans_lt ad)
    rwa [← e] at x
  · intro o
    have x := (f o).2.2 _ u
    rw [← e] at x
    exact x

def LiveSector (ζ : ℂ) (Y : Laws M) (S : ℝ) :=
  ‖ζ‖ = 1 ∧ ∀ U, energy U ≤ S → Y.a U ≠ 0 → 1/2 ≤ (direction ζ Y U).re

lemma on_live
    (prices : book.Balanced s₂ t L₀ T₀ n) (hi : i ≤ n)
    (res : Reserve t a b c r s₂ ε) (ha : a ≤ 1) (ad : a < d)
    (reg : J₁.Regular) (good : J₁.good) (dom : ∀ V, J₁.p V ≠ 0 → J₁.e V ≠ 0)
    (loc : Localized t a b d k book i v J₁)
    (cap : Cap v.grid k T₀ r t s₂.r S₀)
    (h : ∀ V : Field v.grid, energy V ≤ S₀ → |Real.log ‖determinant k V‖| ≤ H) :
    (∃ ζ, LiveSector ζ J₁ S₀) ∧
    ∃ z, Relative J₁ (H+1) S₀ z ∧ J₁.loss 1 = delta z := by
  rcases loc with ⟨_,e⟩|⟨supp,Y,g,yg,tag⟩
  · subst J₁
    have a₀ := bare_sector rfl cap (β := v.coupling)
    exact ⟨⟨1,a₀.unit,fun V p _ => a₀.admits V p⟩,
      0,bare_relative cap h _,by rw [Laws.zero_loss _ _ (Laws.nonzero ..)]; simp [delta]⟩
  obtain ⟨y,hg,f⟩ := tag
  have e : v = z₀ i := congrArg Sigma.fst hg
  subst v
  have t₁ : y = book.rows i := eq_of_heq (Sigma.mk.inj hg).2
  subst y
  refine ⟨⟨conj (ph (book.scalar i .signed)),by rw [RCLike.norm_conj,norm_ph (f .signed).2.1],
    fun V p hn => ?_⟩,book.collected i,fun V p m => ?_,?_⟩
  · obtain ⟨g₀,v⟩ := enter_iff.mp (supp V (Or.inl hn))
    have y₀ : J₁.a (rotate g₀ V) = Y.a (rotate g₀ V) := g _ v .signed
    rw [direction_eq,← reg.a.inv g₀ V,y₀]
    exact cap_read prices hi f res ha cap (res.patch v) ((energy_rotated _ _).trans_le p)
  · by_cases b₀ : J₁.e V = 0
    · have np : J₁.p V = 0 := Classical.byContradiction fun hp => dom V hp b₀
      have na : J₁.a V = 0 := Classical.byContradiction fun hp => (Laws.alive good hp).2.1.ne' b₀
      cases m
      · simp [Forest.component,na]
      · change ‖(J₁.e V:ℂ)‖ ≤ _
        simp [b₀,na]
      · change ‖(J₁.p V:ℂ)‖ ≤ _
        simp [np,na]
    obtain ⟨g₀,v⟩ := enter_iff.mp (supp V (Or.inr b₀))
    have y₀ : J₁.a (rotate g₀ V) = Y.a (rotate g₀ V) := g _ v .signed
    have e₀ := (energy_rotated g₀ V).trans_le p
    rw [← (Forest.component_admitted reg m).inv g₀ V,g _ v m,← reg.a.inv g₀ V,y₀]
    exact relative_read prices hi f res ha ad cap (res.patch v) e₀ (h _ e₀) m
  · have hb := res.live.trans res.strict
    have h₀ : (1:Field (z₀ i).grid) ∈ patch _ t b :=
      ⟨0,by simpa using hb.le,exp_zero _⟩
    rw [agree_loss g h₀]
    exact identity_loss prices hi f ad yg (hb.le.trans res.stays)

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
