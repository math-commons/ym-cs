import MovingWindow
import PhysicalHistory
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

open scoped ContDiff
open YMCS.Stationary Germ
variable {τ β : ℝ} {A : Field (fine l M) → ℝ} {J : Schur.Cov (fine l M)}
    (B : Branch l M β τ A)

open Window

theorem form_unique {f : Space2 l M → ℝ} (U V : Form f) : U = V := by
  have e : U.op = V.op :=
    LinearMap.ext (HighForm.conjugate (R := LinearIsometryEquiv.refl ℝ (Space2 l M))
      V.symm U.symm V.second U.second (Eventually.of_forall fun _ => rfl))
  cases U
  cases V
  congr

lemma compact_patch {P : Field M → Prop} (h : ∀ᶠ V in 𝓝 1, P V) :
    ∃ Q : Set (Field M), Q ∈ 𝓝 1 ∧ IsCompact Q ∧ ∀ V ∈ Q, P V := by
  obtain ⟨Q,p,d,c⟩ := LocallyCompactSpace.local_compact_nhds 1 {V | P V} h
  exact ⟨Q,p,c,fun _ a => d a⟩

variable {Q : Set (Field M)} {m H q : ℝ}

/-- A chart with a compact parameter set. Its domain in full
coordinates is saturated with every possible site gauge. -/
theorem actual_domain (hQ : IsCompact Q) (a : ∀ V ∈ Q, Small q V ∧ Location B V)
    (h : Matched B m H q) (p : 0 < m) (k : 0 < H) (t r : ℝ) :
    ∃ D : Window l M, ∀ V ∈ Q, ∀ W : Form (Slice.bare l M τ
        (normalizedAction β A) V (B.center V)),
      safe W t r → Identifies D W t r := by
  have w (v : Q) := (h.2.2.1 _ (a _ v.property).1).2
  choose F u using w
  have g : Standard Q (normalizedAction β A) B.center τ t (sweep B F t) := by
    constructor
    · exact fun V b => ⟨(h.2.2.1 _ (a V b).1).1,F ⟨V,b⟩,sweep_at B F t b⟩
    · exact fun V b f e =>
        ⟨h.1 _ _ (a V b).1 (a _ e).1,h.2.2.2 _ _ (a V b).1 (a _ e).1⟩
  have b : Chart Q r (sweep B F t) :=
    g.verified hQ (continuous_window B F (fun _ j => (a _ j).2) p k u hQ)
  refine ⟨b.window,?_⟩
  intro V j W d
  apply identify W b j (h.2.2.1 _ (a V j).1).1 d
  intro X _
  rw [sweep_at B F t j,form_unique (F ⟨V,j⟩) W]
  rfl

theorem windows (old : Solved τ (fine l M) β J A) (d : 0 < τ)
    (h : Matched B m H q) (j : 0 < q) (p : 0 < m) (k : 0 < H) :
    ∃ Q ∈ 𝓝 (1:Field M), IsCompact Q ∧ (∀ V ∈ Q, Small q V) ∧
    ∀ t r, ∃ D : Window l M, ∀ V ∈ Q,
      ∀ W : Form (Slice.bare l M τ (normalizedAction β A) V (B.center V)),
        safe W t r → Identifies D W t r := by
  obtain ⟨Q,x,c,w⟩ := compact_patch ((near_small j).and (local_continuity B old d))
  exact ⟨Q,x,c,fun _ b => (w _ b).1,actual_domain B c w h p k⟩

end
end YMCS.Torus.Vacuum.Comparison
