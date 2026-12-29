import LevelReturnRoute
/-!
# One unrestricted channel applied to both sides of a charged difference
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}

def uncut (l : ℕ+) (k : ℤ) (i : ℕ) (x : Record) := observed l 1 k i x.coupling x.shape
def held (s : ℝ) (x : Record) := capLaw s x.law

def Shrinking {M N : Shape} (Q : Laws M → Laws N) :=
  ∀ I J, ‖asDensity (Q I) - asDensity (Q J)‖ ≤ ‖asDensity I - asDensity J‖

def Push (l : ℕ+) (k : ℤ) (s σ : ℝ) (i : ℕ) (x y : Record) :=
  ∃ Q : Laws x.shape → Laws y.shape, Shrinking Q ∧
    Q (uncut l k i x) = uncut l k (i+1) y ∧
    ‖asDensity (Q (held s x)) - asDensity (held s y)‖ ≤
      exp (-(8*σ*x.coupling)) * fullMass x

theorem Passage.pushes (pay : Repairs g.scheme l K₀ b₀ z q v (8*σ) a r)
    (sz : faces R ≤ 648) (f : Passage P a h s δ p w r d i x y)
    (mesh : AtMesh g.scheme R j y)
    (repair : Removal a r b₀ K₀ z q v x) : Push l K₀ s σ i x y := by
  have bill := f.error pay sz mesh repair
  cases f with
  | @push M β I A G F B E W core fiber fit guard back pos =>
    let Q := fun J : Laws (fine l M) => J.out (Cut.whole l M) pos.le
    refine ⟨Q,?_,?_,(one_step guard I pos.le).trans bill⟩
    · intro J K
      simpa only [one_smul] using (apply_ratio (l:=l) (M:=M) pos.le 1 1 J K)
    have e : (l.val:ℝ) * (β/l.val) = β :=
      mul_div_cancel₀ β (by exact_mod_cast l.ne_zero)
    change Q (observed l 1 K₀ i β _) = observed l 1 K₀ (i+1) (β/l.val) M
    simp only [Q,observed,e,div_one,max_eq_left pos.le]

theorem Reel.pushes (pay : Repairs g.scheme l K₀ b₀ z q v (8*σ) a r)
    (sz : faces R ≤ 648) (f : Reel P a h s δ p w r d n X)
    (last : AtMesh g.scheme R j (X n)) (rep : Removals a r b₀ K₀ z q v n X) :
    ∀ i, i < n → Push l K₀ s σ i (X i) (X (i+1)) := by
  intro i u
  exact (f i u).pushes pay sz (f.mesh (S:=g.scheme) rfl last u) (rep i u)

#print axioms Passage.pushes
#print axioms Reel.pushes

end YMCS.Level.PureGuard
