import EntropyOne

/-!
# One fixed adjacent-count budget plus three marked readings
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

open MeasureTheory

open Five.Exterior.LimitRank
variable {δ ε μ D K₀ A₀ : ℝ}
variable {W₁ : Period → ℝ}
open InfiniteBox.Cylinder (Unsplit UniformSeparation crossSection grow_two Flat)
variable {sp : Five.Exterior.Spectrum (rect P)}

open InfiniteBox InfiniteBox.Ninety
variable {κ : Type} {J₀ : Filter κ} {B₀ : κ → Mesh 1}

lemma meter_at_most (k : ℤ) (o : Mesh 1) (v : 0 < H) :
    meter k o ≤ log H ↔
      let m := size o 2
      let Z := value (beta 1 o.a) k (size o 0) (size o 1)
      Z m ^ (m+1) ≤ H * Z (m+1)^m := by
  let m := size o 2
  let Z := value (beta 1 o.a) k (size o 0) (size o 1)
  have u : ∀ n, 0 < Z n := value_pos (Stencil.beta_pos o).le k _ _
  change log (Z m) - m * (log (Z (m+1)) - log (Z m)) ≤ log H ↔
    Z m ^ (m+1) ≤ H * Z (m+1)^m
  rw [← log_le_log_iff (pow_pos (u m) _) (mul_pos v (pow_pos (u (m+1)) _)),
    log_mul v.ne' (pow_pos (u (m+1)) _).ne',log_pow,log_pow,Nat.cast_add,Nat.cast_one]
  constructor <;> intro h <;> linarith

theorem consecutive_iff (k₀ : ℕ) :
    ThermalBound.Scalar k₀ 1 ↔ ∃ R, 0 < R ∧ Consecutive k₀ R := by
  obtain ⟨_,a,w⟩ := Stress.actual k₀
  exact (one_iff a w).1

theorem one_active [J₀.NeBot] (p : 0 < R) (s : Consecutive k₀ R)
    (u : Tendsto (fun i => (B₀ i).a) J₀ (𝓝 0)) (b : Escape J₀ (fun i => lengths (B₀ i))) :
    Seen k₀ J₀ B₀ ↔ ActivePlane k₀ R := by
  obtain ⟨_,a,w⟩ := Stress.actual k₀
  obtain ⟨_,d,e⟩ := square_rate a w p (s.bound a w p)
  have j := e.2.1
  rw [seen_iff j u b]
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := construct j
  refine ⟨fun h => ?_,fun f => g.active.mp (f.2.2.2.2.2 g).2.1⟩
  have m := Mass.exact_gap j h g
  have l := d.trans_le (m.2.2 _ (e.2.2.2.2.1 g).1)
  refine ⟨j,construct j,(Cylinder.order_from_vacuum j g (g.unique j)).1,l,
    (Space.connected_sharp j h m.1).mpr le_rfl,?_⟩
  intro E _ _ _ T φ h₀
  exact ⟨h₀.unique j,h₀.active.mpr h,(Mass.exact_gap j h h₀).2⟩

theorem physical_iff [J₀.NeBot] (k₀ : ℕ)
    (u : Tendsto (fun i => (B₀ i).a) J₀ (𝓝 0)) (b : Escape J₀ (fun i => lengths (B₀ i))) :
    (∃ R, 0 < R ∧ Consecutive k₀ R ∧ Seen k₀ J₀ B₀) ↔ ThermalBound.Scalar k₀ 1 ∧ Survives k₀ := by
  constructor
  · rintro ⟨R,p,w,s⟩
    have g := (consecutive_iff k₀).mpr ⟨R,p,w⟩
    exact ⟨g,(seen_iff g u b).mp s⟩
  rintro ⟨g,v⟩
  obtain ⟨R,p,w⟩ := (consecutive_iff k₀).mp g
  exact ⟨R,p,w,(seen_iff g u b).mpr v⟩

#print axioms meter_at_most
#print axioms consecutive_iff
#print axioms one_active
#print axioms physical_iff

end YMCS.Marked.Stress.Time
