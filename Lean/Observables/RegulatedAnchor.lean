import RegulatedMass

/-!
# The early period on the same spatial counts has a controlled population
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

def countAt (l : ℕ) (A B : Beam) (w : Mesh 1) (n : ℕ) :=
  pop (beta 1 w.a) l (A.len w) (B.len w) n

lemma mass_read (l : ℕ) (w : Mesh 1) :
    Stress.initialMass l w =
      pop (beta 1 w.a) l (w.sides 0).val (w.sides 1).val (w.sides 2).val := by
  rw [Stress.initialMass,Stress.raw_identity _ _ (w.counts 2),pop,
    Slab.AlongTime.residual,exp_sub,exp_nat_mul,exp_log (Stress.bare_valid (l:ℤ) (w.sides 0).val (w.sides 1).val (Stencil.beta_pos w).le).top]
  rfl

lemma initial_read (l : ℕ) (A B D : Beam) (w : Mesh 1) :
    Stress.initialMass l (rectangle D A B w) = countAt l A B w (D.len w) := by
  rw [mass_read]
  have p : 0 < A.len w := by have := A.big w; omega
  have q : 0 < B.len w := by have := B.big w; omega
  have i : 0 < D.len w := by have := D.big w; omega
  change pop (beta 1 w.a) l (Chart.length (A.len w)).val
    (Chart.length (B.len w)).val (Chart.length (D.len w)).val = _
  rw [length_val p,length_val q,length_val i]
  rfl

lemma count_limit (f : Replicas.Profile l Z₀) (sp : Spectrum (Stress.rect Z₀))
    (A B D : Beam) :
    Tendsto (fun w => countAt l A B w (D.len w)) BoxControl.fine
      (𝓝 (Stress.heatMass (Stress.slice Z₀ A.size B.size) (sp.L A.size B.size) D.size)) := by
  have h := Stress.initial_limit f sp D.pos A.pos B.pos
  exact (h.comp (rect_limit D A B BoxControl.shrinks)).congr (initial_read l A B D)

def LongTime (N₀ : Mesh 1 → ℕ) :=
  Tendsto (fun w : Mesh 1 => w.a * N₀ w) BoxControl.fine atTop

lemma LongTime.past (y : LongTime N₀) (q : 0 < n) :
    ∀ᶠ w in BoxControl.fine, BoxControl.full w n ≤ N₀ w := by
  have v := (arm q).reaches
  filter_upwards [v.eventually (gt_mem_nhds (lt_add_one (length n))),
    (show Tendsto _ _ _ from y).eventually (eventually_ge_atTop (length n+1))] with w e h
  exact_mod_cast (mul_le_mul_iff_right₀ w.pos).mp
    (show w.a*BoxControl.full w n ≤ w.a*N₀ w from (le_of_lt e).trans h)

#print axioms mass_read
#print axioms initial_read
#print axioms count_limit
#print axioms LongTime.past

end YMCS.Marked.InfiniteBox.Cylinder
