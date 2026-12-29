import TorusStressUniformBand
/-! The raw ordered spectrum depends only on the physical spacing and the two spatial counts. The input time count can be arbitrary. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Five.Exterior Real
variable {X : ℕ → ℝ} {i j d : ℕ} {μ c C : ℝ}
variable {S : Spectrum (rect P)} {z₀ : ℝ × ℝ} {V : Region}

def resetTime (q : Mesh 1) : Mesh 1 :=
  ⟨q.a,q.pos,fun i => if i = 2 then q.ref else q.sides i,
    fun i => by split; exact q.ref_count; exact q.counts i,q.ref,q.ref_count,q.nearest⟩

def footprint (q : Mesh 1) := (lengths q 0,lengths q 1)

def Near (V : Region) (G : Mesh 1 → Prop) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ V, ∀ q : Mesh 1, q.a < ε → dist (footprint q) w < ε → G q

lemma reset_close (q : Mesh 1) (e : 0 < x) (a : q.a < x) (m : dist (footprint q) z₀ < x) :
    dist (thermalNode (resetTime q)) (centerNode z₀) < x := by
  rw [Prod.dist_eq,max_lt_iff] at m ⊢
  constructor
  · change dist q.a (0:ℝ) < x
    rwa [Real.dist_eq,sub_zero,abs_of_pos q.pos]
  apply (dist_pi_lt_iff e).mpr
  intro i
  fin_cases i
  · exact m.1
  · exact m.2
  change dist (q.a * q.ref.val) (1:ℝ) < x
  rw [Real.dist_eq]
  exact q.nearest.trans_lt (by linarith [q.pos])

lemma reset_direct (k : ℤ) (q : Mesh 1) : direct k (resetTime q) = direct k q := rfl

lemma Tube.reset {G : Mesh 1 → Prop} (b : Tube V G) :
    Near V (fun q => G (resetTime q)) := by
  obtain ⟨r,p,a⟩ := b
  exact ⟨r,p,fun w e q y z => a w e _ (reset_close q p y z)⟩

theorem cutoff_free (c : CutoffBand k V d) :
    ∃ μ : ℝ, 0 < μ ∧ Near V (suppressed k d μ) := by
  obtain ⟨μ,p,a⟩ := c
  exact ⟨μ,p,a.reset⟩

end YMCS.Marked.Stress
end
