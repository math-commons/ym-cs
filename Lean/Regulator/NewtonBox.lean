import NewtonStep
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j r : ℕ} {x : ℝ} {f g : ℕ → ℝ} {A B : ℝ}
variable {L R F C ε δ c w y : ℝ}
variable {X Y H : ℝ}

abbrev Table := ℕ → ℕ → ℕ → ℝ
abbrev Family := ℝ → ℕ → Table

variable {U : Family}

def Matches (R X Y L F c : ℝ) (f g : Table) :=
  ∀ x y, bandIndex R X F x → bandIndex R Y F y → Accurate R L F c (f x y) (g x y)

def Extension (U : Family) (R c X Y L : ℝ) :=
  ∃ (E : ℝ → Table → Table) (b : ℝ), 0 < b ∧
    ∀ᶠ F in atTop, ∀ n G,
      Matches R (2*R) (2*R) (2*R) F c (U F n) G →
      Matches R X Y L F b (U F n) (E F G)

def BalancedTrace (U : Family) :=
  (∀ᶠ F in atTop, ∀ n x y, AxisTrace (U F n x y)) ∧
  (∀ᶠ F in atTop, ∀ n x y t, 0 < x → 0 < y → 0 < t → U F n x y t = U F n t x y) ∧
  ∀ R X Y L, 0 < R → 0 < X → 0 < Y → 0 < L →
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ F in atTop, ∀ n x y t,
    bandIndex R X F x → bandIndex R Y F y → bandIndex R L F t → U F n x y t < R*C

lemma Extension.enlarge (e : Extension U R c X Y L) (z : BalancedTrace U)
    (a : 0 < R) (x : 0 < X) (y : 0 < Y) (l : 2*R ≤ L) :
    Extension U R c X Y (L+R/32) := by
  obtain ⟨E,b,p,h⟩ := e
  obtain ⟨C,u,v⟩ := z.2.2 R X Y L a x y (by linarith)
  obtain ⟨r,d,g,m,t,w⟩ := step_precision a p ((L+R/32)*C)
  refine ⟨fun F G i j => advance R L C F r (E F G i j),d,m,?_⟩
  filter_upwards [h,v,w,order_fits a g,z.1] with F f s i j o n G k u₀ v₀ b₁ b₂
  exact step_works a l j.1 u j.2.1 j.2.2 t i (o n _ _) (fun _ => s n _ _ _ b₁ b₂)
    (f n G k u₀ v₀ b₁ b₂)

end
end YMCS.Torus.ShortTrace
