import Scaling

open Matrix MvPolynomial
open scoped BigOperators

namespace Lavi

noncomputable def weight (A : Matrix LaviIndex LaviIndex Q) (g h : LaviPerm) : Q :=
  ∏ i, A (g i) (h i)

noncomputable def pairSum (A : Matrix LaviIndex LaviIndex Q) (v : LaviPerm → Q) : Q :=
  ∑ g : LaviPerm, ∑ h : LaviPerm, weight A g h * v g * v h

lemma weight_reindex (e g h : LaviPerm) :
    (∏ i : LaviIndex, gram (e.symm (g i)) (e.symm (h i))) =
      weight gram (e.symm.permCongr g) (e.symm.permCongr h) := by
  unfold weight
  rw [← e.symm.prod_comp (fun i => gram ((e.symm.permCongr g) i) ((e.symm.permCongr h) i))]
  simp

lemma weight_scale (e : LaviPerm) (s : LaviIndex → ℝ) (g h : LaviPerm) :
    (∏ i : LaviIndex, scaleSubst e s (laviGram (g i) (h i))) =
      mon (MvPolynomial.C (scaleFactor s)) * weight gram (e.symm.permCongr g) (e.symm.permCongr h) :=
  (scale_prod e s g h).trans (congrArg (mon (MvPolynomial.C (scaleFactor s)) * ·) (weight_reindex e g h))

lemma weight_one (g : LaviPerm) : weight gram g 1 = ∏ i : LaviIndex, gram (g i) i := rfl

lemma scale_permanent (e : LaviPerm) (s : LaviIndex → ℝ) :
    scaleSubst e s laviGram.permanent =
      mon (MvPolynomial.C (scaleFactor s)) * subst laviGram.permanent := by
  have hw (g : LaviPerm) :
      (∏ i : LaviIndex, scaleSubst e s (laviGram (g i) i)) =
        mon (MvPolynomial.C (scaleFactor s)) * weight gram (e.symm.permCongr g) 1 := by
    simpa only [show e.symm.permCongr (1 : LaviPerm) = 1 from Equiv.permCongr_refl e.symm, show ∀ i : LaviIndex, (1 : LaviPerm) i = i from fun _ => rfl]
      using weight_scale e s g 1
  simp only [Matrix.permanent, map_sum, map_prod, eval_gram, hw, ← Finset.mul_sum, ← weight_one]
  exact congrArg (mon (MvPolynomial.C (scaleFactor s)) * ·)
    (e.symm.permCongr.sum_comp (fun g => weight gram g 1))

lemma sum_pairs_reindex {R : Type*} [AddCommMonoid R] (e : LaviPerm ≃ LaviPerm)
    (f : LaviPerm → LaviPerm → R) :
    (∑ g, ∑ h, f (e g) (e h)) = ∑ g, ∑ h, f g h := by
  simp_rw [e.sum_comp (f _)]
  exact e.sum_comp (fun g => ∑ h, f g h)

lemma scale_pairs (e : LaviPerm) (s : LaviIndex → ℝ) :
    scaleSubst e s (∑ g : LaviPerm, ∑ h : LaviPerm,
      (∏ i : LaviIndex, laviGram (g i) (h i)) * laviZ g * laviZ h) =
      mon (MvPolynomial.C (scaleFactor s)) * pairSum gram z := by
  let w (g h : LaviPerm) : Q := weight gram g h * z g * z h
  have hw (g h : LaviPerm) :
      ((∏ i : LaviIndex, scaleSubst e s (laviGram (g i) (h i))) *
        z (e.symm.permCongr g)) * z (e.symm.permCongr h) =
        mon (MvPolynomial.C (scaleFactor s)) * w (e.symm.permCongr g) (e.symm.permCongr h) := by
    rw [weight_scale]
    simp only [w, mul_assoc]
  simp only [map_sum, map_prod, map_mul, scale_Z, hw, ← Finset.mul_sum]
  exact congrArg (mon (MvPolynomial.C (scaleFactor s)) * ·) (sum_pairs_reindex e.symm.permCongr w)

lemma scale_gap (e : LaviPerm) (s : LaviIndex → ℝ) :
    scaleSubst e s laviGap = mon (MvPolynomial.C (scaleFactor s)) * subst laviGap := by
  have hn : scaleSubst e s (∑ g : LaviPerm, laviZ g^2) = subst (∑ g : LaviPerm, laviZ g^2) := by
    simp only [map_sum, map_pow, scale_Z, eval_Z]
    exact e.symm.permCongr.sum_comp (fun g => z g ^ 2)
  have hpair : subst (∑ g : LaviPerm, ∑ h : LaviPerm,
      (∏ i : LaviIndex, laviGram (g i) (h i)) * laviZ g * laviZ h) = pairSum gram z := by
    simp only [pairSum, weight, map_sum, map_mul, map_prod, eval_gram, eval_Z]
  simp only [laviGap, map_sub, map_mul, scale_permanent, hn, scale_pairs, hpair]
  rw [mul_sub, mul_assoc]

end Lavi
