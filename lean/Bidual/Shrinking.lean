module

public import Bidual.Upper

@[expose] public section

/-!
A functional cannot detect arbitrarily late unit blocks with fixed strength:
a sum of many such blocks would have squared norm growing at most linearly.
-/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel


section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def pull (T : E →L[ℝ] F) : D F →L[ℝ] D E :=
  LinearMap.mkContinuous
    ({ toFun := fun f : D F => f.comp T
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : D F →ₗ[ℝ] D E)
    ‖T‖ fun f => by rw [mul_comm]; exact f.opNorm_comp_le T

@[simp] lemma pull_val (T : E →L[ℝ] F) (f : D F) (x : E) : pull T f x = f (T x) := rfl

lemma no_growth (f : D E) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ n : ℕ, ∃ x : E, ‖x‖^2 ≤ 9 * (n:ℝ) ∧ (n:ℝ)*δ ≤ f x) : False := by
  obtain ⟨n,hn⟩ := exists_nat_gt (9*‖f‖^2 / δ^2)
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  obtain ⟨x,hx,hfx⟩ := h n
  have hh := hfx.trans ((le_abs_self _).trans (abs_apply _ _))
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)*δ) hh 2
  rw [mul_pow,mul_pow] at hs
  have hp := hs.trans (mul_le_mul_of_nonneg_left hx (sq_nonneg ‖f‖))
  have hq := (div_lt_iff₀ (by positivity : 0 < δ^2)).mp hn
  nlinarith only [hp,mul_lt_mul_of_pos_left hq hn']
end

namespace Grid

lemma pull_keep_le (s : Set ℕ) (f : D Grid) : ‖pull (keep s) f‖ ≤ ‖f‖ := by
  refine (pull (keep s) f).opNorm_le_bound (norm_nonneg _) fun x => ?_
  rw [pull_val]
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (keep_le s x) (norm_nonneg f))

lemma back_antitone (f : D Grid) :
    Antitone (fun m => ‖pull (back m) f‖) := by
  intro m l h
  have he : pull (back l) (pull (back m) f) = pull (back l) f := by
    ext x
    simp only [pull_val, back_back h]
  change ‖pull (back l) f‖ ≤ ‖pull (back m) f‖
  rw [← he]
  exact pull_keep_le ..

lemma late_vector (f : D Grid) {δ : ℝ} {m : ℕ} (h : δ < ‖pull (back m) f‖) :
    ∃ (y : Grid) (k : ℕ), m ≤ k ∧ Before y k ∧ After y m ∧ ‖y‖ ≤ 1 ∧ δ < f y := by
  obtain ⟨v,hv,hfv⟩ := pos_test _ h
  let w := back m v
  have ht := f.continuous.continuousAt.tendsto.comp (front_converges w)
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop m).and (ht.eventually_const_lt hfv)).exists
  refine ⟨front k w,k,hk,front_before w k,?_,
    (keep_le _ _).trans ((keep_le _ _).trans hv),hk'⟩
  intro i hi
  rw [front_val,ite_eq_left (hi.trans_le hk)]
  exact back_after v m i hi

lemma small_back (f : D Grid) {δ : ℝ} (hd : 0 < δ) :
    ∃ m, ‖pull (back m) f‖ ≤ δ := by
  by_contra! h
  have build (n : ℕ) : ∃ (x : Grid) (m : ℕ), Before x m ∧ Capped x ∧
      ‖x‖^2 ≤ 9 * (n:ℝ) ∧ (n:ℝ)*δ ≤ f x := by
    induction n with
    | zero =>
      refine ⟨0,0,fun _ _ => rfl,unit_capped (by simp),?_⟩
      simp
    | succ n ih =>
      obtain ⟨x,m,hx,hc,hn,hf⟩ := ih
      obtain ⟨j,hj,hup⟩ := upper hx hc
      obtain ⟨y,k,hk,hy,ha,hyn,hfy⟩ := late_vector f (h j)
      have hxj : Before x j := fun i hi => hx i (hj.trans hi)
      refine ⟨x+y,k,?_,cap_add hc (unit_capped hyn) hxj ha,?_,?_⟩
      · intro i hi
        rw [data_add,Pi.add_apply,hxj i (hk.trans hi),hy i hi,zero_add]
      · rw [Nat.cast_succ]; linarith [hup y ha hyn]
      · rw [Nat.cast_succ,map_add]; linarith
  apply no_growth f hd
  intro n
  obtain ⟨x,_,_,_,hn,hf⟩ := build n
  exact ⟨x,hn,hf⟩

lemma pull_split (m : ℕ) (f : D Grid) : pull (front m) f + pull (back m) f = f := by
  ext x
  rw [add_apply,pull_val,pull_val,← map_add,split]

lemma dual_front_converges (f : D Grid) : Tendsto (fun m => pull (front m) f) atTop (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := small_back f (half_pos hε)
  filter_upwards [eventually_ge_atTop m] with l hl
  rw [dist_comm,dist_eq_norm,sub_eq_of_eq_add' (pull_split l f).symm]
  exact ((back_antitone f hl).trans hm).trans_lt (half_lt_self hε)

end Grid
end Diestel
