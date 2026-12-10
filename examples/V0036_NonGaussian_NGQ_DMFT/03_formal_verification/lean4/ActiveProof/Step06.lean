import DMFTFoundations

noncomputable section

namespace V0036Cert

open DMFTFoundations
open scoped BigOperators

abbrev step06_Vec3 := Fin 3 → ℝ
abbrev step06_Mat3 := Fin 3 → Fin 3 → ℝ

def step06_dot3 (u v : step06_Vec3) : ℝ :=
  ∑ i : Fin 3, u i * v i

def step06_matVec3 (A : step06_Mat3) (v : step06_Vec3) : step06_Vec3 :=
  fun i => ∑ j : Fin 3, A i j * v j

private lemma step06_dot3_add_r (u v₁ v₂ : step06_Vec3) :
    step06_dot3 u (fun i => v₁ i + v₂ i) =
      step06_dot3 u v₁ + step06_dot3 u v₂ := by
  unfold step06_dot3
  calc
    (∑ i : Fin 3, u i * (v₁ i + v₂ i))
        = ∑ i : Fin 3, (u i * v₁ i + u i * v₂ i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
    _ = (∑ i : Fin 3, u i * v₁ i) + (∑ i : Fin 3, u i * v₂ i) := by
            rw [Finset.sum_add_distrib]

private lemma step06_dot3_scale_r (u : step06_Vec3) (c : ℝ) (v : step06_Vec3) :
    step06_dot3 u (fun i => c * v i) = c * step06_dot3 u v := by
  unfold step06_dot3
  calc
    (∑ i : Fin 3, u i * (c * v i))
        = ∑ i : Fin 3, c * (u i * v i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
    _ = c * (∑ i : Fin 3, u i * v i) := by
            rw [Finset.mul_sum]

private lemma step06_sum_dot3_comm (B : ℕ) (u : step06_Vec3)
    (v : Fin B → step06_Vec3) :
    (∑ b : Fin B, step06_dot3 u (v b)) =
      step06_dot3 u (fun i => ∑ b : Fin B, v b i) := by
  unfold step06_dot3
  calc
    (∑ b : Fin B, ∑ i : Fin 3, u i * v b i)
        = ∑ i : Fin 3, ∑ b : Fin B, u i * v b i := by
            rw [Finset.sum_comm]
    _ = ∑ i : Fin 3, u i * (∑ b : Fin B, v b i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mul_sum]

private lemma step06_dot3_comm (u v : step06_Vec3) :
    step06_dot3 u v = step06_dot3 v u := by
  unfold step06_dot3
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem v0036_ngq_step06_weighted_macro_split
    (Q : step06_Mat3) (Λ Hbar : step06_Vec3)
    (B : ℕ) (hB : (B : ℝ) ≠ 0)
    (H : Fin B → step06_Vec3) (Hn : step06_Vec3)
    (hHn : ∀ i, Hn i = (1 / (B : ℝ)) * (∑ b : Fin B, H b i))
    (D : step06_Vec3)
    (hD : ∀ i, D i = Hn i - Hbar i)
    (hQ : ∀ i, step06_matVec3 Q Λ i = D i)
    (Qinv : step06_Mat3)
    (hQinv : ∀ i, step06_matVec3 Qinv D i = Λ i) :
    - (1 / 2 : ℝ) * step06_dot3 Λ (step06_matVec3 Q Λ)
        - step06_dot3 Λ Hbar
        + (∑ b : Fin B, (1 / (B : ℝ)) * step06_dot3 Λ (H b))
      = (1 / 2 : ℝ) * step06_dot3 D (step06_matVec3 Qinv D) := by
  have htraj :
      (∑ b : Fin B, (1 / (B : ℝ)) * step06_dot3 Λ (H b))
        = step06_dot3 Λ Hn := by
    calc
      (∑ b : Fin B, (1 / (B : ℝ)) * step06_dot3 Λ (H b))
          = (1 / (B : ℝ)) * (∑ b : Fin B, step06_dot3 Λ (H b)) := by
              rw [Finset.mul_sum]
      _ = (1 / (B : ℝ)) *
            step06_dot3 Λ (fun i => ∑ b : Fin B, H b i) := by
              rw [step06_sum_dot3_comm]
      _ = step06_dot3 Λ
            (fun i => (1 / (B : ℝ)) * (∑ b : Fin B, H b i)) := by
              rw [step06_dot3_scale_r]
      _ = step06_dot3 Λ Hn := by
              unfold step06_dot3
              apply Finset.sum_congr rfl
              intro i hi
              rw [hHn i]
  have hdotQ : step06_dot3 Λ (step06_matVec3 Q Λ) = step06_dot3 Λ D := by
    unfold step06_dot3
    apply Finset.sum_congr rfl
    intro i hi
    rw [hQ i]
  have hHn_eq : Hn = fun i => Hbar i + D i := by
    funext i
    linarith [hD i]
  have hdotH :
      step06_dot3 Λ Hn = step06_dot3 Λ Hbar + step06_dot3 Λ D := by
    rw [hHn_eq]
    exact step06_dot3_add_r Λ Hbar D
  calc
    - (1 / 2 : ℝ) * step06_dot3 Λ (step06_matVec3 Q Λ)
        - step06_dot3 Λ Hbar
        + (∑ b : Fin B, (1 / (B : ℝ)) * step06_dot3 Λ (H b))
        = - (1 / 2 : ℝ) * step06_dot3 Λ D
            - step06_dot3 Λ Hbar + step06_dot3 Λ Hn := by
              rw [hdotQ, htraj]
    _ = - (1 / 2 : ℝ) * step06_dot3 Λ D
            - step06_dot3 Λ Hbar
            + (step06_dot3 Λ Hbar + step06_dot3 Λ D) := by
              rw [hdotH]
    _ = (1 / 2 : ℝ) * step06_dot3 Λ D := by
              ring
    _ = (1 / 2 : ℝ) * step06_dot3 D (step06_matVec3 Qinv D) := by
              rw [step06_dot3_comm Λ D]
              have hInvDot :
                  step06_dot3 D (step06_matVec3 Qinv D) = step06_dot3 D Λ := by
                unfold step06_dot3
                apply Finset.sum_congr rfl
                intro i hi
                rw [hQinv i]
              rw [hInvDot]

end V0036Cert
