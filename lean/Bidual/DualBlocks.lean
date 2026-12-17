module

public import Bidual.Shrinking

@[expose] public section

/-! Applying the lower estimate to a cut bounds the norm of the sum
of two functionals on opposite sides of the cut. This gives approximation
in the bidual as well. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel


namespace Grid

lemma front_front {m k : ℕ} (hm : m ≤ k) (x : Grid) :
    front m (front k x) = front m x := by
  apply ext
  intro i
  rw [front_val,front_val,front_val]
  rcases lt_or_ge i m with h | h
  · rw [ite_eq_left (h.trans_le hm)]
  · rw [ite_eq_right h.not_gt,ite_eq_right h.not_gt]

lemma back_front (m k : ℕ) (x : Grid) :
    front k (back m x) = back m (front k x) := by
  apply ext
  intro i
  rw [front_val,back_val,back_val,front_val]
  by_cases h : i < k <;> by_cases h' : m ≤ i <;> simp only [h,h',↓reduceIte]

def Early (f : D Grid) (m : ℕ) : Prop := ∀ x, f (front m x) = f x
def Late (f : D Grid) (m : ℕ) : Prop := ∀ x, f (back m x) = f x

lemma dual_upper {f g : D Grid} {m : ℕ} (he : Early f m) (hl : Late g m) :
    ‖f+g‖^2 ≤ ‖f‖^2 + ‖g‖^2 := by
  have hn := add_nonneg (sq_nonneg ‖f‖) (sq_nonneg ‖g‖)
  apply (Real.le_sqrt (norm_nonneg _) hn).mp
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
  intro x hx
  rw [Real.norm_eq_abs,add_apply,← he x,← hl x]
  refine (abs_add_le ..).trans ((add_le_add (abs_apply _ _) (abs_apply _ _)).trans ?_)
  apply (Real.le_sqrt (by positivity) hn).mpr
  have h := lower x m
  rw [hx,one_pow] at h
  have hh := mul_le_of_le_one_right hn h
  nlinarith only [hh,sq_nonneg (‖f‖ * ‖back m x‖ - ‖g‖ * ‖front m x‖)]

lemma late_form (z : D (D Grid)) {δ : ℝ} {m : ℕ}
    (h : δ < ‖pull (pull (back m)) z‖) :
    ∃ (g : D Grid) (k : ℕ), m ≤ k ∧ Early g k ∧ Late g m ∧ ‖g‖ ≤ 1 ∧ δ < z g := by
  obtain ⟨f,hf,hzf⟩ := pos_test _ h
  let w := pull (back m) f
  have ht := z.continuous.continuousAt.tendsto.comp (dual_front_converges w)
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop m).and (ht.eventually_const_lt hzf)).exists
  refine ⟨pull (front k) w,k,hk,?_,?_,
    (pull_keep_le _ _).trans ((pull_keep_le _ _).trans hf),hk'⟩
  · intro x
    change w (front k (front k x)) = w (front k x)
    rw [front_front le_rfl]
  · intro x
    dsimp only [w]
    simp only [pull_val,back_front,back_back le_rfl]

lemma small_dual_back (z : D (D Grid)) {δ : ℝ} (hd : 0 < δ) :
    ∃ m, ‖pull (pull (back m)) z‖ ≤ δ := by
  by_contra! h
  have build (n : ℕ) : ∃ (f : D Grid) (m : ℕ), Early f m ∧
      ‖f‖^2 ≤ 9 * (n:ℝ) ∧ (n:ℝ)*δ ≤ z f := by
    induction n with
    | zero =>
      refine ⟨0,0,fun _ => rfl,?_⟩
      simp
    | succ n ih =>
      obtain ⟨f,m,he,hn,hf⟩ := ih
      obtain ⟨g,k,hk,hg,hl,hgn,hzg⟩ := late_form z (h m)
      refine ⟨f+g,k,?_,?_,?_⟩
      · intro x
        rw [add_apply, add_apply, hg x, ← he (front k x), front_front hk, he x]
      · rw [Nat.cast_succ]; nlinarith [dual_upper he hl,norm_nonneg g]
      · rw [Nat.cast_succ,map_add]; linarith
  apply no_growth z hd
  intro n
  obtain ⟨f,_,_,hn,hf⟩ := build n
  exact ⟨f,hn,hf⟩

end Grid
end Diestel
