module

public import Bidual.Disjoint
public import Bidual.SmallDifference

@[expose] public section

/-!
The Grothendieck theorem for bounded real sequences. A hypothetical failure of
weak convergence yields large disjoint tests by keeping their total mass small
for an ultralimit of positive majorants.
-/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Row

open Set
open scoped Classical

lemma find_piece {f μ : ℕ → D Row} (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0))
    {C : ℝ} (hC : 0 < C) (hb : ∀ n, ‖f n‖ ≤ C) (hm : ∀ n, Dominates (f n) (μ n))
    {u : Free} {ν : D Row} (hp : Positive ν)
    (hu : ∀ x, Tendsto (fun n => μ n x) u.filt (𝓝 (ν x)))
    {z : D (D Row)} {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ᶠ n in u.filt, 8*δ ≤ |z (f n)|)
    {M : ℝ} (hM : 0 < M) (hM' : ‖z‖+‖z‖ ≤ M)
    (N : ℕ) (s : Set ℕ) (hs : ν (mask s) < δ/M) :
    ∃ (t : Set ℕ) (n : ℕ) (w : Row), ν (mask (s ∪ t)) < δ/M ∧
      Disjoint s t ∧ N ≤ n ∧ ‖w‖ ≤ M ∧ (∀ k ∉ t, w k = 0) ∧ δ < |f n w| := by
  let r := δ/C
  have hr : 0 < r := div_pos hδ hC
  have he : 0 < (δ/M - ν (mask s)) * r^2 := mul_pos (sub_pos.mpr hs) (by positivity)
  obtain ⟨x,hx,hxy⟩ := small_difference f z hp hδ he
  obtain ⟨n,hn,hzn,hsn,hxn⟩ := ((Eventually.filter_mono u.2 (eventually_ge_atTop N)).and
    (hz.and (((hu (mask s)).eventually_lt_const hs).and
      (((hf x).mono_left u.2).abs.eventually_lt_const (show |(0:ℝ)| < δ by simpa))))).exists
  obtain ⟨y,hy,hy',hq⟩ := hxy n
  let v := y-x
  have hv : ‖v‖ ≤ M := (norm_sub_le y x).trans ((add_le_add hy hx).trans hM')
  let t := {k : ℕ | k ∉ s ∧ r < |v k|}
  have ht : ν (mask t) < δ/M - ν (mask s) := by
    have hh : r^2 * ν (mask t) ≤ ν (v*v) := by
      rw [← smul_eq_mul, ← map_smul]
      apply hp.mono
      intro k
      rw [smul_val,mask_val,mul_val]
      split
      · next hk =>
          have hl : r < |v k| := hk.2
          nlinarith [sq_abs (v k)]
      · rw [mul_zero]
        exact mul_self_nonneg _
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ r^2)
    rw [mul_comm (r^2) (δ/M - _)]
    exact hh.trans_lt hq
  have hd : Disjoint s t := Set.disjoint_left.mpr fun _ h h' => h'.1 h
  refine ⟨t,n,cut t v,?_,hd,hn,(norm_cut t v).trans hv,fun _ hk => cut_out hk _,?_⟩
  · linarith [mass_union hp s t]
  have hvs : |f n (cut s v)| ≤ δ :=
    (cut_estimate (hm n) s v hv).trans (by
      rw [mul_comm]
      exact ((lt_div_iff₀ hM).mp hsn).le)
  have he' : ‖v - cut s v - cut t v‖ ≤ r := by
    refine bound fun k => ?_
    by_cases hks : k ∈ s
    · have hkt := Set.disjoint_left.mp hd hks
      rw [sub_val,sub_val,cut_in hks,cut_out hkt]
      simpa using hr.le
    · by_cases hkt : k ∈ t
      · rw [sub_val,sub_val,cut_out hks,cut_in hkt]
        simpa using hr.le
      · have hk : |v k| ≤ r := le_of_not_gt (fun hl => hkt ⟨hks,hl⟩)
        rwa [sub_val,sub_val,cut_out hks,cut_out hkt,sub_zero,sub_zero]
  have herror : |f n (v - cut s v - cut t v)| ≤ δ :=
    (abs_apply _ _).trans ((mul_le_mul (hb n) he' (norm_nonneg _) hC.le).trans (by
      dsimp [r]; rw [mul_div_cancel₀ _ hC.ne']))
  rw [map_sub,map_sub,show f n v = f n y - f n x from map_sub ..] at herror
  rcases le_abs.mp hzn with h | h <;> rw [lt_abs]
  · left; linarith [abs_le.mp herror,abs_le.mp hvs,abs_lt.mp hxn,abs_lt.mp hy']
  · right; linarith [abs_le.mp herror,abs_le.mp hvs,abs_lt.mp hxn,abs_lt.mp hy']

theorem groth : Groth Row := by
  apply groth_of_zero
  intro f hf z
  obtain ⟨C,hC,hb⟩ := null_bound hf
  choose μ hμ hm using fun n => majorant (f n)
  have hbc (n : ℕ) : ‖μ n‖ ≤ C := (hμ n).trans (hb n)
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra ht
  let δ := ε/8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨u,hz⟩ := Free.select (P := fun n => 8*δ ≤ |z (f n)|) (by
    intro hh
    apply ht
    filter_upwards [hh] with n hn
    rw [Real.dist_eq,sub_zero]
    dsimp [δ] at hn
    linarith)
  let ν := u.weakLim μ C hbc
  have hu (x : Row) : Tendsto (fun n => μ n x) u.filt (𝓝 (ν x)) := u.tendsto_weakLim μ C hbc x
  have hp : Positive ν := fun x hx => ge_of_tendsto (hu x)
    (Eventually.of_forall fun n => (hm n).positive x hx)
  let M := ‖z‖ + ‖z‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hM' : ‖z‖+‖z‖ ≤ M := by dsimp [M]; linarith
  let p (_ : ℕ) (s : Set ℕ) := ν (mask s) < δ/M
  let r (i : ℕ) (s a : Set ℕ) := ∃ (t : Set ℕ) (n : ℕ) (w : Row),
    a = s ∪ t ∧ Disjoint s t ∧ i ≤ n ∧ ‖w‖ ≤ M ∧ (∀ k ∉ t, w k = 0) ∧ δ < |f n w|
  obtain ⟨s,_,hs⟩ := iterate_steps (p := p) (r := r)
    ⟨∅, by simp only [p,mask_empty,map_zero]; exact div_pos hδ hM⟩ (by
      intro i s h
      obtain ⟨t,n,w,ht',ht⟩ := find_piece hf hC hb hm hp hu hδ hz hM hM' i s h
      exact ⟨s ∪ t,ht',t,n,w,rfl,ht⟩)
  dsimp only [r] at hs
  choose E l y he hd hl hy ho hh using hs
  have sm : Monotone s := monotone_nat_of_le_succ (by
    intro n
    rw [he n]
    exact subset_union_left)
  have hdis (i j : ℕ) (hij : i < j) : Disjoint (E i) (E j) := by
    have hsub : E i ⊆ s (i+1) := by rw [he i]; exact subset_union_right
    exact (hd j).mono_left (hsub.trans (sm hij))
  have hpair : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdis i j h
    · exact (hdis j i h).symm
  exact disjoint_tests hf hpair hM hδ hy ho hl hh
end Row
end Diestel
