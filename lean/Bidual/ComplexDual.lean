module

public import Bidual.Positive
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Extend

@[expose] public section

/-!
A complex normed space is Grothendieck precisely when its underlying real
space is. We also identify the two biduals as real normed spaces.
-/
noncomputable section
open Filter Topology
namespace Diestel
abbrev CD (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] ℂ

def CGroth (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  ∀ (f : ℕ → CD E) (g : CD E), (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
    ∀ z : CD (CD E), Tendsto (fun n => z (f n)) atTop (𝓝 (z g))

section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

def extendDual : D E ≃L[ℝ] CD E := StrongDual.extendRCLikeL (𝕜 := ℂ) (F := E)

lemma extend_val (f : D E) (x : E) :
    extendDual E f x = (f x : ℂ) - Complex.I * (f (Complex.I • x) : ℂ) := rfl

lemma restrict_val (f : CD E) (x : E) : (extendDual E).symm f x = (f x).re := rfl

lemma re_extend (f : D E) (x : E) : (extendDual E f x).re = f x := by
  rw [← restrict_val,ContinuousLinearEquiv.symm_apply_apply]

def extendBidual : D (D E) ≃L[ℝ] CD (CD E) :=
  ((extendDual E).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans (extendDual (CD E))

lemma complex_of_real (h : Groth E) : CGroth E := by
  intro f g hf z
  let r := (extendDual E).symm
  let w := (z.restrictScalars ℝ).comp (extendDual E).toContinuousLinearMap
  have ht := h (fun n => r (f n)) (r g) (fun x =>
    Complex.continuous_re.continuousAt.tendsto.comp (hf x))
  have hr : Tendsto (fun n => (z (f n)).re) atTop (𝓝 (z g).re) := by
    have hr' := ht (Complex.reCLM.comp w)
    simpa only [w,r,ContinuousLinearMap.comp_apply,Complex.reCLM_apply,
      ContinuousLinearMap.coe_restrictScalars',ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using hr'
  have hi : Tendsto (fun n => (z (f n)).im) atTop (𝓝 (z g).im) := by
    have hi' := ht (Complex.imCLM.comp w)
    simpa only [w,r,ContinuousLinearMap.comp_apply,Complex.imCLM_apply,
      ContinuousLinearMap.coe_restrictScalars',ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using hi'
  simpa only [Complex.re_add_im] using hr.ofReal.add (hi.ofReal.mul_const Complex.I)

lemma real_of_complex (h : CGroth E) : Groth E := by
  intro f g hf z
  have ht (x : E) : Tendsto (fun n => extendDual E (f n) x) atTop (𝓝 (extendDual E g x)) := by
    simp only [extend_val]
    exact (hf x).ofReal.sub ((hf (Complex.I • x)).ofReal.const_mul Complex.I)
  let w := z.comp (extendDual E).symm.toContinuousLinearMap
  have hh := h (fun n => extendDual E (f n)) (extendDual E g) ht (extendDual (CD E) w)
  have he (v : D E) : (extendDual (CD E) w (extendDual E v)).re = z v := by
    rw [re_extend]
    change z ((extendDual E).symm (extendDual E v)) = z v
    rw [ContinuousLinearEquiv.symm_apply_apply]
  simpa only [Function.comp_def,he] using Complex.continuous_re.continuousAt.tendsto.comp hh

end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma groth_retract (i : E →L[ℝ] F) (r : F →L[ℝ] E) (hi : ∀ x, r (i x) = x)
    (h : Groth F) : Groth E := by
  have he (f : D E) : pull i (pull r f) = f := by
    ext x
    rw [pull_val,pull_val,hi]
  intro f g hf z
  have ht := h (fun n => pull r (f n)) (pull r g) (fun x => hf (r x)) (z.comp (pull i))
  simpa only [ContinuousLinearMap.comp_apply,he] using ht

lemma groth_two (a b : E →L[ℝ] F) (p q : F →L[ℝ] E) (hs : ∀ x, a (p x) + b (q x) = x)
    (h : Groth E) : Groth F := by
  have he (f : D F) : pull p (pull a f) + pull q (pull b f) = f := by
    ext x
    rw [add_apply,pull_val,pull_val,pull_val,pull_val,← map_add,hs]
  intro f g hf z
  have ht (u : E →L[ℝ] F) (v : F →L[ℝ] E) :=
    h (fun n => pull u (f n)) (pull u g) (fun x => hf (u x)) (z.comp (pull v))
  simpa only [ContinuousLinearMap.comp_apply,← map_add,he] using (ht a p).add (ht b q)

lemma groth_bidual_retract (i : E →L[ℝ] F) (r : F →L[ℝ] E) (hi : ∀ x, r (i x) = x)
    (h : Groth (D (D F))) : Groth (D (D E)) := by
  apply groth_retract (pull (pull i)) (pull (pull r)) _ h
  intro x
  ext f
  simp only [pull_val]
  congr 1
  ext y
  rw [pull_val,pull_val,hi]

end
end Diestel
