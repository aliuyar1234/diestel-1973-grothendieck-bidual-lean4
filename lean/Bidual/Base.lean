module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
Real duals, bounded rows and their scalar limits.
The generalized limits used below are always along filters finer than atTop.
-/
noncomputable section
open Filter Topology
open scoped ENNReal

namespace Diestel

abbrev D (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

def Groth (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (f : ℕ → D E) (g : D E),
    (∀ x : E, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
      ∀ z : D (D E), Tendsto (fun n => z (f n)) atTop (𝓝 (z g))

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma groth_of_zero (h : ∀ (f : ℕ → D E),
    (∀ x : E, Tendsto (fun n => f n x) atTop (𝓝 0)) →
    ∀ z : D (D E), Tendsto (fun n => z (f n)) atTop (𝓝 0)) : Groth E := by
  intro f g hf z
  have ht := h (fun n => f n - g) (fun x => by
    simpa using (hf x).sub (tendsto_const_nhds (x := g x))) z
  simpa using ht.add (tendsto_const_nhds (x := z g))

lemma null_bound [CompleteSpace E] {f : ℕ → D E}
    (h : ∀ x : E, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ‖f n‖ ≤ C := by
  obtain ⟨C,hC⟩ := banach_steinhaus (g := f) fun x => by
    obtain ⟨r, hr⟩ := (h x).norm.bddAbove_range
    exact ⟨r,fun i => hr (Set.mem_range_self i)⟩
  exact ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..),
    fun n => (hC n).trans (le_max_right ..)⟩

lemma abs_apply (f : D E) (x : E) : |f x| ≤ ‖f‖ * ‖x‖ := by
  simpa only [Real.norm_eq_abs] using f.le_opNorm x

lemma pos_test (f : D E) {r : ℝ} (h : r < ‖f‖) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ r < f x := by
  obtain ⟨x,hx,hfx⟩ := f.exists_lt_apply_of_lt_opNorm h
  rw [Real.norm_eq_abs,lt_abs] at hfx
  rcases hfx with hp | hn
  · exact ⟨x,hx.le,hp⟩
  · exact ⟨-x, by simpa using hx.le, by rw [map_neg]; linarith⟩

end

abbrev Row := lp (fun _ : ℕ => ℝ) ∞

namespace Row

lemma coord (x : Row) (i : ℕ) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x i

lemma bound {x : Row} {c : ℝ} (h : ∀ i, |x i| ≤ c) : ‖x‖ ≤ c :=
  lp.norm_le_of_forall_le' c fun i => by simpa only [Real.norm_eq_abs] using h i

def make (f : ℕ → ℝ) (M : ℝ) (h : ∀ i, |f i| ≤ M) : Row :=
  ⟨f, memℓp_infty_iff.mpr ⟨M, by
    rintro _ ⟨i,rfl⟩
    exact (Real.norm_eq_abs _).le.trans (h i)⟩⟩

@[simp] lemma make_val (f : ℕ → ℝ) (M : ℝ) (h : ∀ i, |f i| ≤ M) (i : ℕ) :
    make f M h i = f i := rfl

def ev (i : ℕ) : D Row := lp.evalCLM ℝ (fun _ : ℕ => ℝ) ∞ i

@[simp] lemma ev_val (i : ℕ) (x : Row) : ev i x = x i := rfl

lemma ev_le (i : ℕ) : ‖ev i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun x hx => ?_
  rw [Real.norm_eq_abs, ev_val]
  exact (coord x i).trans hx.le

end Row

abbrev Free := {u : Ultrafilter ℕ // (u : Filter ℕ) ≤ atTop}

namespace Free

instance : Inhabited Free := ⟨⟨Ultrafilter.of atTop, Ultrafilter.of_le atTop⟩⟩

abbrev filt (u : Free) := (u.1 : Filter ℕ)

lemma select {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) :
    ∃ u : Free, ∀ᶠ n in u.filt, P n := by
  have hb := frequently_iff_neBot.mp h
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (atTop ⊓ 𝓟 {n | P n} : Filter ℕ)
  exact ⟨⟨u, hu.trans inf_le_left⟩, (le_principal_iff.mp (hu.trans inf_le_right))⟩

def valLim (u : Free) (f : ℕ → ℝ) := limUnder u.filt f

lemma converge (u : Free) {f : ℕ → ℝ} {M : ℝ} (h : ∀ i, |f i| ≤ M) :
    Tendsto f u.filt (𝓝 (u.valLim f)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨r,_,hr⟩ := (isCompact_Icc (a := -M) (b := M)).ultrafilter_le_nhds'
    (Ultrafilter.map f u.1) (by
      rw [Ultrafilter.mem_map, ← Ultrafilter.mem_coe]
      exact Eventually.of_forall fun i => abs_le.mp (h i))
  rw [Ultrafilter.coe_map] at hr
  exact ⟨r,hr⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (u : Free) (f : ℕ → D E) (C : ℝ) (h : ∀ n, ‖f n‖ ≤ C)

include h in
lemma converge_eval (x : E) :
    Tendsto (fun n => f n x) u.filt (𝓝 (u.valLim fun n => f n x)) :=
  u.converge (M := C * ‖x‖) fun n => (abs_apply _ _).trans
    (mul_le_mul_of_nonneg_right (h n) (norm_nonneg _))

def weakLim : D E :=
  LinearMap.mkContinuous
    { toFun := fun x => u.valLim (fun n => f n x)
      map_add' := fun x y => tendsto_nhds_unique (u.converge_eval f C h (x+y))
        (by simpa only [map_add] using
          (u.converge_eval f C h x).add (u.converge_eval f C h y))
      map_smul' := fun c x => tendsto_nhds_unique (u.converge_eval f C h (c • x))
        (by simpa only [map_smul, RingHom.id_apply] using
          (u.converge_eval f C h x).const_smul c) }
    C (fun x => le_of_tendsto (u.converge_eval f C h x).norm
      (Eventually.of_forall fun n => ((f n).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (h n) (norm_nonneg x))))

lemma tendsto_weakLim (x : E) :
    Tendsto (fun n => f n x) u.filt (𝓝 (u.weakLim f C h x)) :=
  u.converge_eval f C h x

lemma norm_weakLim (hC : 0 ≤ C) : ‖u.weakLim f C h‖ ≤ C := by
  refine (u.weakLim f C h).opNorm_le_bound hC ?_
  intro x
  exact le_of_tendsto (u.tendsto_weakLim f C h x).norm (Eventually.of_forall fun n =>
    ((f n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (h n) (norm_nonneg x)))

def evalAt (x : E) : D (D E) := ContinuousLinearMap.apply ℝ ℝ x

@[simp] lemma evalAt_val (x : E) (g : D E) : evalAt x g = g x := rfl

lemma evalAt_le (x : E) : ‖evalAt x‖ ≤ ‖x‖ := by
  apply (evalAt x).opNorm_le_bound (norm_nonneg _)
  intro g
  rw [evalAt_val,mul_comm]
  exact g.le_opNorm x
end

def read (u : Free) : D Row := u.weakLim Row.ev 1 Row.ev_le

lemma norm_read (u : Free) : ‖u.read‖ ≤ 1 :=
  u.norm_weakLim Row.ev 1 Row.ev_le zero_le_one

lemma tendsto_read (u : Free) (x : Row) :
    Tendsto (fun n => x n) u.filt (𝓝 (u.read x)) :=
  u.tendsto_weakLim Row.ev 1 Row.ev_le x

lemma read_of_tendsto (u : Free) {x : Row} {r : ℝ}
    (h : Tendsto (fun n => x n) atTop (𝓝 r)) : u.read x = r :=
  tendsto_nhds_unique (u.tendsto_read x) (h.mono_left u.2)

lemma eventually_small {x : Row} {r : ℝ} (h : ∀ u : Free, |u.read x| < r) :
    ∀ᶠ n in atTop, |x n| < r := by
  by_contra ht
  obtain ⟨u,hu⟩ := select (P := fun n => r ≤ |x n|) (by
    intro hno
    exact ht (hno.mono fun _ hh => lt_of_not_ge hh))
  exact (h u).not_ge (ge_of_tendsto (u.tendsto_read x).abs hu)

end Free
end Diestel
