import EntropyMesh

/-!
# A one-radius criterion using only continuum entropy
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}
variable {I : Type} [Fintype I] {W : ℕ → ℂ} {c : I → ℝ} {s : I → ℕ}

open Five.Exterior.OneSquare Five.Exterior.OneSquare.Gibbs.Adjacent
open Five.Exterior.Slab.AlongTime.Pressure (size)
variable {R H : ℝ} {k₀ : ℕ} {o : Mesh 1}

lemma pair_of_entropy (a : Regular P) (w : Replicas.Profile k P)
    (q : 0 < t) (p : 0 < R) (u : 0 < H) (s : squareEntropy P R t < log H) :
    Pair 1 k 1 t H (fun _ => 1) := by
  haveI := Thin.live one_pos p q
  exact ⟨R,p,((meter_limit a w p q).eventually (gt_mem_nhds s)).frequently.mono
    (fun o h => (meter_iff k o u).mpr h)⟩

lemma entropy_of_tail (a : Regular P) (w : Replicas.Profile k P)
    (q : 0 < t) (u : 0 < H) (b : Tail 1 k 1 t H) :
    ∀ᶠ R in atTop, squareEntropy P R t ≤ log H := by
  filter_upwards [eventually_gt_atTop 0,b] with R p h
  haveI := Thin.live one_pos p q
  exact le_of_tendsto (meter_limit a w p q)
    (h.mono fun o z => ((meter_iff k o u).mp (z _ le_rfl _ one_pos)).le)

theorem exact_entropy (o : 0 < r) (p : (r:ℝ) < H) (u : H < (r:ℝ)+1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (n : ℕ) (P : Period → ℝ), Regular P → Replicas.Profile n P →
      ((∃ R, 0 < R ∧ squareEntropy P R t ≤ log H) ↔ ThermalBound.Scalar n r) ∧
      (ThermalBound.Scalar n r ↔ ∀ᶠ R in atTop, squareEntropy P R t < log H) := by
  obtain ⟨b,h,y⟩ := exists_between p
  obtain ⟨d,j,v⟩ := exists_between u
  have e : (0:ℝ) < r := by exact_mod_cast o
  filter_upwards [self_mem_nhdsWithin,raw_exact o h (y.trans u),raw_exact o (p.trans j) v]
    with t g m i n P a w
  have f : (∃ R, 0 < R ∧ squareEntropy P R t ≤ log H) → ThermalBound.Scalar n r := by
    rintro ⟨R,q,z⟩
    exact ((i n 1 one_pos).2 _ (fun _ => one_pos)).mp
      (pair_of_entropy a w g q ((e.trans p).trans j) (z.trans_lt (log_lt_log (e.trans p) j)))
  have k : ThermalBound.Scalar n r → ∀ᶠ R in atTop, squareEntropy P R t < log H :=
    fun b₀ => (entropy_of_tail a w g (e.trans h) ((m n 1 one_pos).1.mpr b₀)).mono
      fun _ z => z.trans_lt (log_lt_log (e.trans h) y)
  have z : (∀ᶠ R in atTop, squareEntropy P R t < log H) →
      ∃ R, 0 < R ∧ squareEntropy P R t ≤ log H := by
    intro s
    obtain ⟨R,q,r⟩ := ((eventually_gt_atTop 0).and s).exists
    exact ⟨R,q,r.le⟩
  exact ⟨⟨f,z ∘ k⟩,⟨k,f ∘ z⟩⟩

#print axioms pair_of_entropy
#print axioms entropy_of_tail
#print axioms exact_entropy

end YMCS.Marked.Stress.Time
