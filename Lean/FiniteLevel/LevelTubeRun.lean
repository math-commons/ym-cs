import LevelTubeRecord
/-!
# History and its signed mass record with identical endpoints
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

def startRecord (l : ℕ+) (n : ℕ) (M : Shape) (β : ℝ) (k : ℤ) : Record :=
  ⟨Thermal.grid l M n,(l.val:ℝ)^n*β,origin l n M β k⟩

lemma start_step (l : ℕ+) (n : ℕ) (M : Shape) (β : ℝ) (k : ℤ) :
    startRecord l (n+1) M (β/l.val) k = startRecord l n (fine l M) β k := by
  have e : (l.val:ℝ) * (β/l.val) = β :=
    mul_div_cancel₀ β (by exact_mod_cast l.ne_zero)
  unfold startRecord origin
  rw [shift_grid,pow_succ,mul_assoc,e]

def Recorded (P : Plan l 1) (a h s δ p w r : ℝ) (d n : ℕ) (M : Shape) (β : ℝ) (k : ℤ)
    (I : Laws M) (X : ℕ → Record) :=
  X 0 = startRecord l n M β k ∧ X n = ⟨M,β,I⟩ ∧ Reel P a h s δ p w r d n X

theorem Choice.lift (f : Choice P a h s δ p w r d m) (k : ℤ)
    (route : P.Has n M β C A₀ G) (hb : 0 < β) (hm : Tall m M) :
    ∃ I b y X, History P a δ p w s r k n M β C A₀ G I b y ∧
      Recorded P a h s δ p w r d n M β k I X := by
  unfold Plan.Has at route
  induction route with
  | @first M β b G v =>
    refine ⟨_,_,_,fun _ => ⟨M,β,Laws.start M β k⟩,.bare _ b (.first _ b v),?_,rfl,?_⟩
    · simp only [startRecord,origin,pow_zero,one_mul,Thermal.grid]
    · intro i hi; omega
  | @next N β C A n G F prev B step ok price ih =>
    have hp : 0 < (l.val : ℝ) := by exact_mod_cast l.prop
    have pb : 0 < β := (div_pos_iff_of_pos_right hp).mp hb
    have tall : Tall m (fine l N) := fun i =>
      (hm i).trans (Nat.le_mul_of_pos_left _ l.prop)
    obtain ⟨I,b,y,X,old,x₀,x₁,reel⟩ := ih pb tall
    have post : P.Has (n+1) N (β/l.val) (Schur.step l N 1 C) B.output F :=
      .next prev B step ok price
    obtain ⟨E,W,c,u,j,o,z⟩ := f.room.step (B:=B) prev post (√(β/l.val))⁻¹
      (inv_pos.mpr (sqrt_pos.mpr hb))
    have gd := f.guard hm o z
    let end₀ : Record := ⟨N,β/l.val,I.out (trimTube W h).cut hb.le⟩
    refine ⟨_,_,_,Function.update X (n+1) end₀,.step old B post c j o gd hb,
      ?_,Function.update_self _ _ _,reel.append ?_⟩
    · rw [Function.update_of_ne (by omega : 0 ≠ n+1),x₀,start_step]
    · rw [x₁]
      exact .push B (F:=F) c u o gd z hb

theorem Choice.run (f : Choice P a h s δ p w r d m) (k : ℤ) (n : ℕ)
    (hb : 0 < β) (hm : Tall m M) :
    ∃ C A G I b y X, History P a δ p w s r k n M β C A G I b y ∧
      Recorded P a h s δ p w r d n M β k I X := by
  obtain ⟨C,A,G,z⟩ := P.runs n M β hb
  exact ⟨C,A,G,f.lift k z hb hm⟩

#print axioms Choice.lift
#print axioms Choice.run

end YMCS.Level.PureGuard
