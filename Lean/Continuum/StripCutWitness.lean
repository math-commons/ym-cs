import StripCutSame
/-! A same-circumference two-time witness directly in the regulator. No lower bound on this difference is assumed in the unconditional statements. -/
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
open MeasureTheory
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ} {S : Spectrum (box G R)}
    {U : FamilyTests α R L} {σ : ℕ → ℕ → ℕ} {Z : ℕ → ℕ → ℝ → ℝ}
    {ρ : ℕ → FiniteMeasure ℝ}

def SameTest (g : ℝ) (k : ℤ) (U : FamilyTests α R L) (j : ℕ) (b δ : ℝ) :=
  ∀ᶠ i in atTop, ∀ᶠ n in atTop, δ ≤ twoGap (beta g (α n)) k (U j i n)
    (ticksAt α R (L i-2*b) n - 1) (ticksAt α R b n - 1)

lemma outer_mass (d : Iterated g k U μ σ φ Z ρ) (p : 0 < b)
    (e : ∀ᶠ i in atTop, δ ≤ Z j i b - Z j i (2*b)) :
    4*δ ≤ (ρ j : Measure ℝ).real (Set.Ioi 0) := by
  have r : Laplace (ρ j : Measure ℝ) (transform (ρ j)) := ⟨d.support j,fun _ _ => rfl⟩
  have a := ge_of_tendsto (d.outer_delta j p) (d.volume.tendsto_atTop.eventually e)
  exact (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 4)).trans (r.two_times p.le)

def WitnessPairs (g : ℝ) (k : ℤ) (R μ : ℝ) :=
  ∀ α : ℕ → ℝ, (∀ i, 0 < α i) → Tendsto α atTop (𝓝[>] 0) →
    ∀ L : ℕ → ℝ, (∀ i, 0 < L i) → Tendsto L atTop atTop →
    ∀ U : FamilyTests α R L, ∃ σ φ Z ρ, Iterated g k U μ σ φ Z ρ ∧
      ∀ j (b δ : ℝ), 0 < b → SameTest g k U j b δ →
        4*δ ≤ (ρ j : Measure ℝ).real (Set.Ioi 0)

theorem with_witness (r : 0 < R) (d : FixedPairs g k G R S) (f : Common (box G R) μ) :
    WitnessPairs g k R μ := by
  intro α p e L a l U
  choose σ Q z y using fun i => d α p e (L i) (L i) (a i) (a i) (fun j => U j i)
  let P := fun j i => Q i j
  have c (j : ℕ) : UniformColumns (P j) := ⟨1,.of_forall fun i => (y i j).1⟩
  obtain ⟨φ,ν,q,t⟩ := f S L P (fun _ => 0) l (fun j => Or.inl (c j))
  let Z := fun j => corr S L (P j) μ 0
  have w : Iterated g k U μ σ φ Z (fun j => spectral (ν j)) :=
    ⟨z,q,fun j i _ b h => (y i j).2.sample p e r (z i) μ b h,
      fun j => (t j).represented,fun j => (t j).support,fun j => (t j).excluded⟩
  refine ⟨σ,φ,Z,fun j => spectral (ν j),w,?_⟩
  intro j b δ h u
  apply outer_mass w h
  filter_upwards [l.eventually (eventually_gt_atTop (2*b)),u] with i v k
  exact (y i j).2.same_lower p e r (z i) h v μ k

theorem raw_witness (q : 0 < g) {H : ℝ} (a : 0 < H) (e : 0 < R)
    (w : Witness g k H R ε 1) (j : ε ≤ 1/102400) :
    ∃ μ : ℝ, 0 < μ ∧ WitnessPairs g k R μ := by
  obtain ⟨G,v,d,_,b,_⟩ := raw_result k q e a
  have u := b ε j w 0
  rw [show ObservationGrid.slide G 0 = G by funext L; simp [ObservationGrid.slide]] at u
  obtain ⟨S⟩ := candidate_spectrum v q e
  have h : FixedPairs g k G R S :=
    fun _ a t _ _ h l => fixed (any_profile v d a t) a t q e h l S
  obtain ⟨μ,m,f⟩ := countable_result u
  exact ⟨μ,m,with_witness e h f⟩

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
