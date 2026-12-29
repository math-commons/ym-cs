import RadiusTests

/-!
# Local gauge invariance of the centered series on the actual real chart
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}

open Real
variable {I J : Laws M} {x y c R B E D₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.ObservationGrid YMCS.Depth
variable {p : Setup l τ k} {γ ξ d C W : ℝ} {j : ℕ}

open YMCS.Torus.Cells
variable {s : ℝ} {I₀ J₀ : Laws (Cells.fine l M)} {S : CapScheme l τ k}

open YMCS.MarkedIntegral (Bounded)
variable {f : Field (Cells.fine l M) → ℂ} {g : Field M → ℂ}
variable {Q : Comparison.Cut l M} {r β ρ σ η δ : ℝ}

variable {W₀ : Laws N} {A₀ : ℝ} {i : ℕ}

variable {φ : Fin n → Field (Cells.fine l M) → ℂ}
  {ψ : Fin n → Field M → ℂ} {w : Fin n → ℝ} {Y₀ : Field M}
  {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Z₀ : Ω → ℂ} {L₀ : Fin n → Ω → ℂ}

variable {G₀ κ θ D₁ : ℝ} {q : ℕ}

open YMCS.Torus.Vacuum.Slice (rateOut)
variable {Y : Field M → ℝ} {path : Ladder p γ ξ A₀ C ρ W₀ i F Y I J}
variable {t : StartMark n}

variable {S₀ : LadderScheme l τ k} {H₁ : Shape}

variable {u : ℝ × ℕ}

open YMCS.Torus.Vacuum.Slice (Form Modes)
open YMCS.Torus.Vacuum.Slice.Continuation
open Forest.Repeated
variable {ε : ℝ} {Y₁ : Field (Cells.fine l M)} {D₃ : Field (Cells.fine l M) → ℝ}
    {T₃ : Form (Slice.bare l M τ D₃ Y₀ Y₁)} {U₁ : Comparison.Window l M}

variable {A₁ P₁ : Field (Cells.fine l M) → ℝ}
    {B₁ : Branch l M β τ A₁} {E₁ : Branch l M β τ P₁} {hε : 0 ≤ heat τ ε}
    {u₁ : Slice.AngleSlot M → ℝ}

variable {ι 𝒜 : Type} [Fintype ι] [LinearOrder ι] [Countable 𝒜]
    {V₀ : Vertices.Input ι 𝒜 Colour.Triple ℂ}
    {P₀ : Vertices.Parameters} {tag : 𝒜 → Option (Fin n)} {v₀ : 𝒜 → ℂ}
    {c₁ : Fin n → ℂ} {e₀ : Slice.Free l M ↪ ι}

open YMCS.Marked.Rows
open YMCS.Torus.Vacuum.Slice (Free Scaled anchor)
variable {Λ' Δ : Type} [Countable Λ'] [Countable Δ]
    {V' : Vertices.Input (Free l M) Λ' Colour.Triple ℂ}
    {v' : Λ' → ℂ} {D' : Λ' → ℝ}
    {W' : Vertices.Input (Free l M) Δ Colour.Triple ℂ}
    {a' : Δ → Fin n} {w' : Δ → ℂ} {d' : Δ → ℝ}
    {q' : Fin n → Scaled l M}


open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open YMCS.Torus.Vacuum.Slice
open YMCS.HighForm.Series

open YMCS.Torus.Vacuum.Slice (AngleSlot)
open YMCS.Torus.Vacuum.Slice.BoundMarks (correction)
variable {D₄ : Fin n → AbsoluteSeries.A (TwoFields.Key l M (AngleSlot M))}
  {q₄ : Fin n → Site (Cells.fine l M)} {G₄ : TwoFields.Source l M (AngleSlot M)} {ξ₄ : ℝ}

variable {q₅ : Fin n → Site M} {w₁ : Fin n → ℝ}
variable {L₅ : TwoFields.LiftRows l M (AngleSlot M)}

variable {z z₁ : Fin n → ℂ} {T₀ T₁ : ℝ} {ψ₁ : Fin n → Field M → ℂ}

variable {K : ℝ} {V₅ : Set (View n M)} {C₅ : Field M → Field (Cells.fine l M)}

variable {D₂ : Allowance S₀} {t₀ : ℝ} {h₀ : ℕ}

variable {i₀ j₀ : Fin n} {T₅ : Field N → Field M} {m₀ d₀ : ℕ}

variable {V₆ : Set (View n N)} {C₆ : ℝ}

open YMCS.MeanSeries

variable {g₆ : Field M → ℂ} {x₆ : Site M} {x₇ : Site (Cells.fine l M)}

open YMCS.Ward
open YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
variable {X₇ : AbsoluteComposition.Series (AngleSlot M)} {o₇ : ℂ}


lemma read_trimmed (x : FieldSeries p.t p.c (fun U => g U - o₇) X₇) :
    FieldSeries p.t p.c (fun U => g U - (o₇ + AbsoluteSeries.entry 0 X₇)) (AnalyticHistory.trim X₇) := by
  intro u h v
  rw [AnalyticHistory.trim_eq,map_sub,x u h v]
  simp only [sub_add_eq_sub_sub]
  congr 1
  change Evaluation.test _ _ = _
  rw [basis_eval,(unitPoint _ _).zero,one_mul]

lemma vacuum_trimmed (X : AbsoluteComposition.Series (AngleSlot M)) :
    Ward.Scalar.value (AnalyticHistory.trim X) 0 = 0 := by
  rw [Ward.Scalar.at_zero,AnalyticHistory.trim_eq]
  have a : AbsoluteSeries.entry 0 (X - atom 0 (AbsoluteSeries.entry 0 X)) = AbsoluteSeries.entry 0 X - AbsoluteSeries.entry (0 : AngleSlot M →₀ ℕ) (atom 0 (AbsoluteSeries.entry 0 X)) :=
    map_sub (AbsoluteSeries.projection (0 : AngleSlot M →₀ ℕ)) X (atom 0 (AbsoluteSeries.entry 0 X))
  rw [a]
  rw [readAtom,if_pos rfl,sub_self]

lemma read_close (h : Continuation.Gate p.t)
    (s : FieldSeries p.t p.c g X₇) :
    ∀ᶠ U in 𝓝 (1:Field M), InPatch p U ∧
      Ward.Scalar.value X₇ (Ward.Link.angular (p.t/2) U) = g U := by
  have near : ∀ᶠ U in 𝓝 (1:Field M), ‖Ward.Link.angular (p.t/2) U‖ ≤ p.c :=
    ((angle_tends (half_pos h.pos)).norm.eventually
      (ge_mem_nhds (by simpa using p.room.live)))
  filter_upwards [near,exp_recovers h] with U z y
  refine ⟨⟨_,z,y⟩,?_⟩
  have b := unit_box (z.trans (chart_small p).le)
  exact (Ward.Scalar.read _ X₇ b).symm.trans ((s _ z b).trans (congrArg g y))

theorem chart_gauge (h : Continuation.Gate p.t) (s : FieldSeries p.t p.c g X₇)
    (e : OnOrbits p g) : Ward.Link.Gauge X₇ (p.t/2) := by
  intro c
  have f : Continuous (fun U : Frames M × Field M => Torus.rotate U.1 U.2) := by
    apply continuous_pi
    intro i
    unfold Torus.rotate
    fun_prop
  have t := f.tendsto ((fun _ => c),1)
  have y : Torus.rotate (fun _ => c) (1 : Field M) = 1 := by
    funext i
    simp [Torus.rotate]
  rw [y] at t
  have a := read_close h s
  filter_upwards [t.eventually a,(continuous_snd.tendsto _).eventually a] with U v u
  exact v.2.trans ((e _ _ u.1 v.1 ⟨U.1,rfl⟩).trans u.2.symm)

theorem Rated.centerSeries (h : Continuation.Gate p.t) (s : Rated p x₆ g B) (e : OnOrbits p g) :
    ∃ (c : ℂ) (X : AbsoluteComposition.Series (AngleSlot M)),
      cost (siteCost p.s₂.r p.s₂.disk.data.pos.le x₆) X ≤ B ∧
      FieldSeries p.t p.c (fun U => g U - c) X ∧
      Ward.Scalar.value X 0 = 0 ∧ Ward.Link.Gauge X (p.t/2) := by
  obtain ⟨z,X,b,w⟩ := s
  have a := read_trimmed (p:=p) (g:=g) (o₇:=z) w
  refine ⟨_,_,(AnalyticHistory.no_loss ..).trans b,a,vacuum_trimmed _,chart_gauge h a ?_⟩
  intro U V x y f
  simp only [e U V x y f]

#print axioms read_trimmed
#print axioms vacuum_trimmed
#print axioms read_close
#print axioms chart_gauge
#print axioms Rated.centerSeries

end YMCS.Marked.XJ.Match.Compatible
