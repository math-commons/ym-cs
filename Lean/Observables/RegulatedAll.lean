import RegulatedSchedule

/-!
# Simultaneous cutoff and cylinder limits for all separated clover products
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.Slab.AlongTime (residual residual_anti residual_nn)
variable {β ε δ z : ℝ} {sp : Spectrum (Stress.rect Z₀)}
variable {N₀ : Mesh 1 → ℕ} {Y₀ : ℕ → ℝ}
variable {J : Coordinates m}

def SameCylinder (l : ℕ) (A B : Beam) (N₀ : Mesh 1 → ℕ) :=
  ∀ {m : ℕ} (P : Plan m), Separated A.size B.size P → ∀ J, Tracks P J →
    Tendsto (fun w => rawAt l A B P J w (N₀ w)) BoxControl.fine
      (𝓝 (limit l A.size B.size P))

theorem joint_words (f : Replicas.Profile l Z₀) (sp : Spectrum (Stress.rect Z₀))
    (h : Stress.Edge (sp.L A.size B.size) d) (y : LongTime N₀) (b : Retains l A B N₀ d) :
    SameCylinder l A B N₀ := by
  intro m P p J k
  let U : Coordinates m := fun w j i => J w j i + ⌊offset P i/w.a⌋
  have t : Tracks (shift P (offset P)) U := by
    intro j i
    refine ((k j i).add (round_limit (offset P i))).congr fun w => ?_
    simp only [U,Int.cast_add,mul_add]
  rw [invariant l A.pos B.pos p (offset P)]
  refine (joint_forward f sp h y b p.moved t).congr fun w => ?_
  symm
  unfold rawAt
  rw [moment_shift _ _ _ _ (fun i => (⌊offset P i/w.a⌋ : ℤ) :
    Site (dim (N₀ w) (A.len w) (B.len w)))]
  refine congrArg (Torus.moment w.a (beta 1 w.a) l w.ref P.labels) ?_
  funext j i
  exact (Int.cast_add (R:=ZMod ((dim (N₀ w) (A.len w) (B.len w)) i).val) (J w j i) ⌊offset P i/w.a⌋).symm

theorem arbitrary_simple (f : Replicas.Profile l Z₀) (sp : Spectrum (Stress.rect Z₀))
    (h : Stress.Edge (sp.L A.size B.size) 1) (y : LongTime N₀) :
    SameCylinder l A B N₀ := joint_words f sp h y (y.one l A B)

theorem simultaneous (l : ℕ) (A B : Beam) :
    ∃ d : ℕ, 0 < d ∧ LongTime (chosen l A B d) ∧
      ∀ N₀, LongTime N₀ → (∀ᶠ w in BoxControl.fine, N₀ w ≤ chosen l A B d w) →
        SameCylinder l A B N₀ := by
  obtain ⟨Z₀,b,f⟩ := Stress.actual (l:ℤ)
  obtain ⟨sp⟩ := spectra b.trace
  obtain ⟨d,h⟩ := Stress.edge_exists (sp.heat _ _ A.pos B.pos)
  refine ⟨d,h.1,chosen_long f sp h,fun N₀ y v => joint_words f sp h y ?_⟩
  intro ε e
  filter_upwards [chosen_keeps f sp h ε e,v,y.past (Nat.succ_pos 0)] with w j i p
  exact j.trans (pop_anti (held w) l _ _ ((BoxControl.full_big w 1).trans p) i)

#print axioms joint_words
#print axioms arbitrary_simple
#print axioms simultaneous

end YMCS.Marked.InfiniteBox.Cylinder
