import TimeHigher

/-!
# Unsubtracted log partition differences of every order at least two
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

def bare (Q : ι → Mesh 1) (k : ℤ) (M J : ι → ℕ) (i : ι) (n : ℕ) :=
  leafLog (beta 1 (Q i).a) k n (M i) (J i)

def space (Q : ι → Mesh 1) (i : ι) := (Q i).a

lemma price (Q : ι → Mesh 1) (k : ℤ) (M J : ι → ℕ) (i : ι)
    (p : 1 ≤ M i) (h : 1 ≤ J i) (n : ℕ) (v : 2 ≤ n) :
    panel (Q i) k n (M i) (J i) =
      adjust (bare Q k M J) (fun i => M i * (J i:ℝ) * offset (Q i) k) i n := by
  have u : Torus.Vacuum.Forest.count (dim n (M i) (J i)) =
      (n:ℝ) * M i * J i :=
    dim_count ⟨n,by omega⟩ ⟨_,p⟩ ⟨_,h⟩
  simp only [adjust,bare,leafLog,panel,ShortTrace.normalized,u,mul_assoc]

theorem signed (a : Regular P) (w : Replicas.Profile k P)
    (e : Tendsto (space Q) l (𝓝 0)) (p : 0 < x) (q : 0 < y)
    (b : tracks (space Q) l M x) (c : tracks (space Q) l J y) (u : 2 ≤ r) :
    movingLimit (space Q) l (diffs (space Q) (bare Q k M J) r)
      (fun t => (-1:ℝ)^r * iteratedDeriv r (fun s => rect P s x y) t) := by
  obtain ⟨X,h⟩ := a.trace.lists p q
  have v : Fine (space Q) l := ⟨fun i => (Q i).pos,e⟩
  have z := higher v (heat_smooth h) (panel_limit (Q:=Q) w e p q b c)
    (fun i => step_valid (Q i) k (M i) (J i)) u
  intro t j N y₀
  refine (z _ j _ y₀).congr' ?_
  filter_upwards [many e b p 1,many e c q 1,many e y₀ j 2] with i g t₀ m
  exact unchanged (space Q) (bare Q k M J) (fun i n => panel (Q i) k n (M i) (J i))
    _ i (price Q k M J i g t₀) u m

theorem actual (k : ℤ) :
    ∃ P, Regular P ∧ Replicas.Profile k P ∧ ∀ {ι : Type} {l : Filter ι} (Q : ι → Mesh 1)
      (N M J : ι → ℕ) (t x y : ℝ), Tendsto (space Q) l (𝓝 0) →
      0 < t → 0 < x → 0 < y → tracks (space Q) l N t → tracks (space Q) l M x →
      tracks (space Q) l J y → ∀ r : ℕ, 2 ≤ r →
      Tendsto (fun i => diffs (space Q) (bare Q k M J) r i (N i)) l
        (𝓝 ((-1:ℝ)^r * iteratedDeriv r (fun s => rect P s x y) t)) := by
  obtain ⟨P,a,w⟩ := Stress.actual k
  refine ⟨P,a,w,?_⟩
  intro ι l Q N M J t x y e p q h n m j r u
  exact signed a w e q h m j u _ p _ n

#print axioms price
#print axioms signed
#print axioms actual

end YMCS.Marked.Stress.Time
