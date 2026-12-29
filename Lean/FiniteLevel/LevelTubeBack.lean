import LevelTubeSteps
/-!
# Backward admissions for the same real cut on every angular scale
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

structure Back (W : Comparison.Window l M) (h : ℝ) (d : ℕ) : Prop where
  outer : ∀ U V, W.cut.accept U V = 1 → V ∈ tube M h
  step : ∀ U V, W.cut.accept U V = 1 → ∀ i, i < d → V ∈ tube M (rad h i) →
    U ∈ tube (fine l M) (rad h (i+1))

lemma Back.returns (f : Back W h d) (y : 0 < d) (z : 0 < h) (i : Inside h a) :
    ReturnBound W s a := by
  intro U V k _
  have j := f.step U V k 0 y (by simpa only [rad,pow_zero,one_mul] using f.outer U V k)
  obtain ⟨g,v,c,e⟩ := tube_mono (rad_le z 1) j
  exact ⟨g,e ▸ i c⟩

variable {E : Branch l M β τ A} {m H D : ℝ}

theorem physical_back (bnd : Shrinks h u d) (z : 0 < h) (i : Inside h p)
    (o : Physical E W p t δ)
    (e : Kinetic E m H q r D) (f : Rooted E q α K) (y : 0 < α)
    (g : 0 < t) (c : 0 ≤ δ) (b : p ≤ q) (fee : K*δ < u)
    (smooth : ∀ {x : ℝ}, 0 < x → x ≤ h → ∀ {v : Space M}, ‖v‖ ≤ x →
      Contract l M x (E.center (lift v))) : Back (trimTube W h) h d := by
  have mem (U V) (j : (trimTube W h).cut.accept U V = 1) :
      (project l M U,V) ∈ W.region ∧ V ∈ tube M h := by
    by_contra a
    have x : (project l M U,V) ∉ (trimTube W h).region := a
    exact zero_ne_one ((Set.indicator_of_notMem x (fun _ => (1:ℝ))).symm.trans j)
  refine ⟨fun U V j => (mem U V j).2,?_⟩
  rintro U V j n x ⟨g₀,v,a₀,v₀⟩
  have p₀ := i (a₀.trans (rad_le z n))
  have q₀ := small_mono p₀ b
  have tr := rotate_tree (on_project l M U) g₀
  have w₀ := (W.frames g₀ _ _ (on_project l M U)).mpr (mem U V j).1
  rw [← v₀] at w₀
  obtain ⟨Z,_⟩ := (e.matched.2.2.1 _ q₀).2
  obtain ⟨X,k,j₀⟩ := recover (o _ p₀ Z) tr w₀
  have in₀ := bnd x (smooth (rad_pos z n) (rad_le z n) a₀) (Y:=offset Z t X)
    (fun j => (bounded_offset (f _ q₀ Z) y g c k j).trans_lt fee)
  unfold Comparison.displaced at j₀
  rw [j₀,tube_gauge] at in₀
  exact (tube_gauge (frame l M U) U).mp in₀

#print axioms Back.returns
#print axioms physical_back

end YMCS.Level.PureGuard
