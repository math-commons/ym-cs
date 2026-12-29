import StripCutWordOuter
import StripCutMixThree
/-! Common infinite-volume limits for products of arbitrary common physical width under the scalar five-box theorem. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}

lemma WordSeries.reflect (w : WordSeries S L k μ h P Z) (o : Outer Z φ E)
    (l : Tendsto L atTop atTop) (s : StrictMono φ) (m : 0 < μ) :
    Reflection E := by
  intro ι τ q D z
  apply ge_of_tendsto (form_limit (B := fun n => reflectedTable (Z (φ n)) ι τ) D z
    (fun i j => o _ (add_pos (q i) (q j)) (ι i) (ι j)))
  have a := l.comp s.tendsto_atTop
  have v : ∀ᶠ n in atTop, ∀ i ∈ D, 2*τ i < L (φ n)-2*h :=
    (eventually_all_finset _).mpr fun i _ =>
      (a.eventually (eventually_gt_atTop (2*τ i+2*h))).mono fun _ u => lt_sub_iff_add_lt.mpr u
  filter_upwards [v,a.eventually (eventually_gt_atTop 0),a.eventually
    (eventually_gt_atTop (2*h))] with n j b y
  exact reflection (S.heat _ _ b b) (fun i => (w.bound (φ n) i).1.1)
    m b (sub_pos.mpr y) (w.formula (φ n)) ι D z (fun i u => ⟨q i,j i u⟩)

structure Iter (g : ℝ) (k : ℤ) (U : Families α R L d) (h μ : ℝ)
    (σ : ℕ → ℕ → ℕ) (φ : ℕ → ℕ) (Z : ℕ → ℝ → Mixed.Table) (E : ℝ → Mixed.Table) : Prop where
  mesh : ∀ i, StrictMono (σ i)
  volume : StrictMono φ
  inner : Mesh g k U h σ Z
  outer : Outer Z φ E
  reflect : Reflection E
  spectral : Spectral E μ
  decay : ∃ V, MatrixGap E V μ

def PlaneWords (g : ℝ) (k : ℤ) (R μ : ℝ) :=
  ∀ α : ℕ → ℝ, (∀ i, 0 < α i) → Tendsto α atTop (𝓝[>] 0) →
    ∀ L : ℕ → ℝ, (∀ i, 0 < L i) → Tendsto L atTop atTop →
    ∀ d h, Width α R d h → ∀ U : Families α R L d,
    ∃ σ φ Z E, Iter g k U h μ σ φ Z E

theorem plane_words (q : 0 < g) (r : 0 < R) (v : Candidate g k G)
    (j : TrueLimit g k G) {D : ℕ} (w : Result (box G R) D) :
    ∃ μ : ℝ, 0 < μ ∧ PlaneWords g k R μ := by
  obtain ⟨S⟩ := candidate_spectrum v q r
  have y : FixedWords g k G R S :=
    fun _ a e _ _ b l _ _ => fixed_words (any_profile v j a e) a e q r b l S
  obtain ⟨μ,m,f⟩ := countable_result w
  refine ⟨μ,m,?_⟩
  intro α p e L a l d h b U
  obtain ⟨σ,Z,P,t,c,u⟩ := y.list p e r a b U μ
  obtain ⟨φ,E,s,o⟩ := u.outer l f
  have z := u.spectral o l s f
  exact ⟨σ,φ,Z,E,t,s,c,o,u.reflect o l s m,z,z.matrix_gap⟩

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
