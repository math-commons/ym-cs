import CompactMinimum
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}

open Schur Cells TreeQuotient

/-- Allow a change of frames after the raw minimization. Only the
linearized curl is needed here. No smallness or gauge condition on the
nonlinear coefficients follows from this definition. -/
def SameCurl (F G : Field M → Field (fine l M)) :=
  ∀ (V : ℝ → Field M) v, atIdentity V v →
    ∀ u, atIdentity (G ∘ V) u →
      ∃ w, atIdentity (F ∘ V) w ∧ ∀ i,
        curl (d _) (components w i) = curl (d _) (components u i)

/-- An actual composition starting at a possibly intermediate Wilson
tower. The final index records the whole fine-field function. -/
inductive Chain {N : Shape} {β : ℝ} {C : Cov N} {A : Field N → ℝ} (h : Tower N β C A) :
    (n : ℕ+) → (M : Shape) → ℝ → Cov M → (Field M → ℝ) → (Field M → Field N) → Prop where
  | id : Chain h 1 N β C A id
  | snoc {n l : ℕ+} {M : Shape} {b τ : ℝ} {D : Cov (fine l M)}
      {F : Field (fine l M) → ℝ} {f : Field (fine l M) → Field N}
      (before : Chain h n (fine l M) b D F f) (ht : 0 < τ)
      (B : Branch l M b τ F) (hc : Continuous B.output)
      (G : Field M → Field (fine l M)) (hg : SameCurl G B.center) :
      Chain h (n*l) M (b/l.val) (Schur.step l M τ D) B.output (f ∘ G)

namespace Chain
variable {n : ℕ+} {N : Shape} {β b : ℝ} {C : Cov N} {A : Field N → ℝ} {h : Tower N β C A}
    {D : Cov M} {F : Field M → ℝ} {f : Field M → Field N}

theorem final_tower (c : Chain h n M b D F f) : Tower M b D F := by
  induction c with
  | id => exact h
  | snoc _ ht B hc _ _ ih => exact .step ih ht B hc

theorem extend {D : Cov (fine l M)} {F : Field (fine l M) → ℝ}
    {f : Field (fine l M) → Field N} (c : Chain h n (fine l M) b D F f)
    {τ : ℝ} (ht : 0 < τ) :
    ∃ G g, Chain h (n*l) M (b/l.val) (Schur.step l M τ D) G g := by
  obtain ⟨r,hc,hz,ha⟩ := tower_properties c.final_tower
  obtain ⟨B,k,_,_⟩ := block_exists r ht ha hz hc
  exact ⟨_,_,.snoc c ht B k B.center (fun _ _ _ u hu => ⟨u,hu,fun _ => rfl⟩)⟩

def stage {D : Cov M} {F : Field M → ℝ} (h : Tower M b D F) (v : Tangent M) (i : Axis) :
    Stage M := ⟨b,D,(tower_properties h).1,components v i⟩

theorem response (c : Chain h n M b D F f) {V : ℝ → Field M} {v : Tangent M}
    (hv : atIdentity V v) : ∃ u, atIdentity (f ∘ V) u ∧
      ∀ i, Interval n (stage h u i) (stage c.final_tower v i) := by
  induction c with
  | id => exact ⟨_,hv,fun _ => .empty _⟩
  | @snoc n l M b τ D F f c ht B _ G hg ih =>
    obtain ⟨r,_,_,ha⟩ := tower_properties c.final_tower
    obtain ⟨u,hu⟩ := B.smooth V v hv
    obtain ⟨w,hw,g⟩ := hg V v hv u hu
    obtain ⟨a,ea,k⟩ := ih hw
    refine ⟨a,ea,fun i => ?_⟩
    obtain ⟨sl,mn⟩ := B.per_color r ht ha hv hu i
    exact .snoc (k i) (components v i) ht sl mn (g i)

theorem curl_response {C : Cov (fine n M)} {A : Field (fine n M) → ℝ}
    {h : Tower (fine n M) β C A} {f : Field M → Field (fine n M)}
    (c : Chain h n M b D F f) {V : ℝ → Field M} {v : Tangent M} (hv : atIdentity V v) :
    ∃ u, atIdentity (f ∘ V) u ∧ ∀ (a : Axis) (p : Mode (fine n M)) (i j : Axis),
      normalized β (fun z _ => curl (d _) (components u a) z i j) p i =
        FourierMinimum.wedge (k p) (fun r => C p r *
          (conj (symbol n M p r) * (stage c.final_tower v a).forceAt (foldMode n M p) r)) i j := by
  obtain ⟨u,hu,r⟩ := c.response hv
  exact ⟨u,hu,fun a p i j => (r a).curl_response p i j⟩

end Chain

end
end YMCS.Torus.Vacuum
