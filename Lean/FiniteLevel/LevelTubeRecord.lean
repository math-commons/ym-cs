import LevelTubeRestrict
/-!
# Keep the actual changing shapes, signed laws and physical windows in one record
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

theorem Back.full (f : Back W h d) (I : Laws (fine l M)) (ht : 0 ≤ t) :
    (I.out W.cut ht).mass = cropped (I.out W.cut ht) h := by
  have eq : (I.out W.cut ht).a =
      (Noise.restrict (I.out W.cut ht) (tube_compact M h).measurableSet).a := by
    funext V
    by_cases i : V ∈ tube M h
    · exact (Set.indicator_of_mem i _).symm
    simp only [Noise.restrict,Set.indicator_of_notMem i]
    change (∫ U, W.cut.K t U V • I.a U ∂prior _) = 0
    rw [← integral_zero (μ:=prior (fine l M)) (G:=ℂ)]
    refine integral_congr_ae (ae_of_all _ ?_)
    intro U
    have a : (project l M U,V) ∉ W.region := fun y =>
      i (f.outer U V (Set.indicator_of_mem y (fun _ => (1:ℝ))))
    simp only [Cut.K,Comparison.Window.cut,Set.indicator_of_notMem a,mul_zero,zero_smul]
  unfold cropped
  rw [← density_mass,← density_mass,density_eq eq]

structure Record where
  shape : Shape
  coupling : ℝ
  law : Laws shape

def fullMass (x : Record) := x.law.mass
def capMass (s : ℝ) (x : Record) := (capLaw s x.law).mass
def capTrace (s : ℝ) (x : Record) := (capLaw s x.law).trace

inductive Passage (P : Plan l 1) (a h s δ p w r : ℝ) (d n : ℕ) : Record → Record → Prop where
  | push {M : Shape} {β : ℝ} {I : Laws (fine l M)} {A : Field (fine l M) → ℝ}
      {G : Dens (fine l M)} {F : Dens M}
      (B : Branch l M β 1 A) {E : Branch l M β 1 (candidate n P.t β A G)}
      {W : Comparison.Window l M} (core : KernelAt P n G F B E)
      (fiber : Physical E W (P.q/2) (√(β/l.val))⁻¹ δ)
      (fit : Fits (trimTube W h) p w a) (guard : Guards (trimTube W h) a s r)
      (back : Back (trimTube W h) h d) (pos : 0 < β/l.val) :
      Passage P a h s δ p w r d n ⟨fine l M,β,I⟩
        ⟨M,β/l.val,I.out (trimTube W h).cut pos.le⟩

def Reel (P : Plan l 1) (a h s δ p w r : ℝ) (d n : ℕ) (X : ℕ → Record) :=
  ∀ i, i < n → Passage P a h s δ p w r d i (X i) (X (i+1))

variable {X : ℕ → Record} {y : Record}

theorem Reel.append (f : Reel P a h s δ p w r d n X)
    (e : Passage P a h s δ p w r d n (X n) y) :
    Reel P a h s δ p w r d (n+1) (Function.update X (n+1) y) := by
  intro i j
  by_cases k : i = n
  · subst i
    simpa using e
  rw [Function.update_of_ne (by omega : i ≠ n+1),
    Function.update_of_ne (by omega : i+1 ≠ n+1)]
  exact f i (by omega)

#print axioms Back.full
#print axioms Reel.append

end YMCS.Level.PureGuard
