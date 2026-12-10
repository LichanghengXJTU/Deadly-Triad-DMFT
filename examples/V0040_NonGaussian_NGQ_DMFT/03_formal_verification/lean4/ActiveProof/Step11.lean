import DMFTFoundations

noncomputable section

namespace V0040Cert

open DMFTFoundations

def step11_P (r s : ℕ) (phi M psi : Mat) (i j : ℕ) : ℝ :=
  sumN r (fun k => sumN s (fun l => phi i k * M k l * psi j l))

def step11_G (phi psi M1 M2 : Mat) (i j k l k' l' : ℕ) : ℝ :=
  (phi i k * M1 k l * psi j l) * (phi i k' * M2 k' l' * psi j l')

def step11_frob (d r s : ℕ) (phi psi M1 M2 : Mat) : ℝ :=
  sumN d (fun i => sumN d (fun j =>
    step11_P r s phi M1 psi i j * step11_P r s phi M2 psi i j))

def step11_gramRHS (d r s : ℕ) (phi psi M1 M2 : Mat) : ℝ :=
  sumN r (fun k => sumN r (fun k' => sumN s (fun l => sumN s (fun l' =>
    (sumN d (fun i => phi i k * phi i k')) * M1 k l *
      (sumN d (fun j => psi j l * psi j l')) * M2 k' l'))))

private lemma step11_prod_sumN (n m : ℕ) (f g : ℕ → ℝ) :
    (sumN n f) * (sumN m g) =
      sumN n (fun i => sumN m (fun j => f i * g j)) := by
  rw [← sumN_scale_r n (sumN m g) f]
  apply sumN_ext
  intro i _
  rw [sumN_scale_l m (f i) g]

private lemma step11_prod_nested (r s r' s' : ℕ) (A B : ℕ → ℕ → ℝ) :
    (sumN r (fun k => sumN s (fun l => A k l))) *
      (sumN r' (fun k' => sumN s' (fun l' => B k' l'))) =
    sumN r (fun k => sumN r' (fun k' =>
      sumN s (fun l => sumN s' (fun l' => A k l * B k' l')))) := by
  rw [step11_prod_sumN r r'
    (fun k => sumN s (fun l => A k l))
    (fun k' => sumN s' (fun l' => B k' l'))]
  apply sumN_ext
  intro k _
  apply sumN_ext
  intro k' _
  rw [step11_prod_sumN s s' (fun l => A k l) (fun l' => B k' l')]

private lemma step11_P_mul (r s : ℕ) (phi psi M1 M2 : Mat) (i j : ℕ) :
    step11_P r s phi M1 psi i j * step11_P r s phi M2 psi i j =
    sumN r (fun k => sumN r (fun k' => sumN s (fun l => sumN s (fun l' =>
      step11_G phi psi M1 M2 i j k l k' l')))) := by
  unfold step11_P step11_G
  exact step11_prod_nested r s r s
    (fun k l => phi i k * M1 k l * psi j l)
    (fun k' l' => phi i k' * M2 k' l' * psi j l')

private lemma step11_move_d_past_two (d a b : ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    sumN d (fun i => sumN a (fun a1 => sumN b (fun b1 => F i a1 b1))) =
    sumN a (fun a1 => sumN b (fun b1 => sumN d (fun i => F i a1 b1))) := by
  rw [sumN_comm d a (fun i a1 => sumN b (fun b1 => F i a1 b1))]
  apply sumN_ext
  intro a1 _
  rw [sumN_comm d b (fun i b1 => F i a1 b1)]

private lemma step11_move_d_past_four (d a b c e : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    sumN d (fun i => sumN a (fun a1 => sumN b (fun b1 => sumN c (fun c1 =>
      sumN e (fun e1 => F i a1 b1 c1 e1))))) =
    sumN a (fun a1 => sumN b (fun b1 => sumN c (fun c1 =>
      sumN e (fun e1 => sumN d (fun i => F i a1 b1 c1 e1))))) := by
  calc
    sumN d (fun i => sumN a (fun a1 => sumN b (fun b1 => sumN c (fun c1 =>
      sumN e (fun e1 => F i a1 b1 c1 e1)))))
        = sumN a (fun a1 => sumN b (fun b1 =>
            sumN d (fun i => sumN c (fun c1 => sumN e (fun e1 =>
              F i a1 b1 c1 e1))))) := by
          exact step11_move_d_past_two d a b
            (fun i a1 b1 => sumN c (fun c1 => sumN e (fun e1 =>
              F i a1 b1 c1 e1)))
    _ = sumN a (fun a1 => sumN b (fun b1 => sumN c (fun c1 =>
            sumN e (fun e1 => sumN d (fun i => F i a1 b1 c1 e1))))) := by
          apply sumN_ext
          intro a1 _
          apply sumN_ext
          intro b1 _
          exact step11_move_d_past_two d c e
            (fun i c1 e1 => F i a1 b1 c1 e1)

private lemma step11_gram_core (d a b c e : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    sumN d (fun i => sumN d (fun j => sumN a (fun a1 => sumN b (fun b1 =>
      sumN c (fun c1 => sumN e (fun e1 => F i j a1 b1 c1 e1)))))) =
    sumN a (fun a1 => sumN b (fun b1 => sumN c (fun c1 =>
      sumN e (fun e1 => sumN d (fun i => sumN d (fun j =>
        F i j a1 b1 c1 e1)))))) := by
  calc
    sumN d (fun i => sumN d (fun j => sumN a (fun a1 => sumN b (fun b1 =>
      sumN c (fun c1 => sumN e (fun e1 => F i j a1 b1 c1 e1))))))
        = sumN d (fun i => sumN a (fun a1 => sumN b (fun b1 =>
            sumN c (fun c1 => sumN e (fun e1 => sumN d (fun j =>
              F i j a1 b1 c1 e1)))))) := by
          apply sumN_ext
          intro i _
          exact step11_move_d_past_four d a b c e
            (fun j a1 b1 c1 e1 => F i j a1 b1 c1 e1)
    _ = sumN a (fun a1 => sumN b (fun b1 => sumN c (fun c1 =>
            sumN e (fun e1 => sumN d (fun i => sumN d (fun j =>
              F i j a1 b1 c1 e1)))))) := by
          exact step11_move_d_past_four d a b c e
            (fun i a1 b1 c1 e1 => sumN d (fun j => F i j a1 b1 c1 e1))

private lemma step11_factor_inner (d : ℕ) (phi psi M1 M2 : Mat)
    (k l k' l' : ℕ) :
    sumN d (fun i => sumN d (fun j =>
      step11_G phi psi M1 M2 i j k l k' l')) =
    (sumN d (fun i => phi i k * phi i k')) * M1 k l *
      (sumN d (fun j => psi j l * psi j l')) * M2 k' l' := by
  unfold step11_G
  have h1 : sumN d (fun i => sumN d (fun j =>
      (phi i k * M1 k l * psi j l) *
        (phi i k' * M2 k' l' * psi j l'))) =
    sumN d (fun i => sumN d (fun j =>
      (phi i k * phi i k') * (psi j l * psi j l') *
        (M1 k l * M2 k' l'))) := by
    apply sumN_ext
    intro i _
    apply sumN_ext
    intro j _
    ring
  rw [h1]
  calc
    sumN d (fun i => sumN d (fun j =>
      (phi i k * phi i k') * (psi j l * psi j l') *
        (M1 k l * M2 k' l')))
        = sumN d (fun i =>
            (sumN d (fun j =>
              (phi i k * phi i k') * (psi j l * psi j l'))) *
              (M1 k l * M2 k' l')) := by
          apply sumN_ext
          intro i _
          rw [sumN_scale_r d (M1 k l * M2 k' l')
            (fun j => (phi i k * phi i k') * (psi j l * psi j l'))]
    _ = (sumN d (fun i => sumN d (fun j =>
            (phi i k * phi i k') * (psi j l * psi j l')))) *
            (M1 k l * M2 k' l') := by
          rw [sumN_scale_r d (M1 k l * M2 k' l')
            (fun i => sumN d (fun j =>
              (phi i k * phi i k') * (psi j l * psi j l')))]
    _ = ((sumN d (fun i => phi i k * phi i k')) *
          (sumN d (fun j => psi j l * psi j l'))) *
            (M1 k l * M2 k' l') := by
          rw [← step11_prod_sumN d d
            (fun i => phi i k * phi i k')
            (fun j => psi j l * psi j l')]
    _ = (sumN d (fun i => phi i k * phi i k')) * M1 k l *
          (sumN d (fun j => psi j l * psi j l')) * M2 k' l' := by
          ring

private lemma step11_gram_eq (d r s : ℕ) (phi psi M1 M2 : Mat) :
    step11_frob d r s phi psi M1 M2 = step11_gramRHS d r s phi psi M1 M2 := by
  unfold step11_frob step11_gramRHS
  calc
    sumN d (fun i => sumN d (fun j =>
      step11_P r s phi M1 psi i j * step11_P r s phi M2 psi i j))
        = sumN d (fun i => sumN d (fun j =>
            sumN r (fun k => sumN r (fun k' => sumN s (fun l =>
              sumN s (fun l' => step11_G phi psi M1 M2 i j k l k' l')))))) := by
          apply sumN_ext
          intro i _
          apply sumN_ext
          intro j _
          exact step11_P_mul r s phi psi M1 M2 i j
    _ = sumN r (fun k => sumN r (fun k' => sumN s (fun l => sumN s (fun l' =>
            sumN d (fun i => sumN d (fun j =>
              step11_G phi psi M1 M2 i j k l k' l')))))) := by
          exact step11_gram_core d r r s s
            (fun i j a1 b1 c1 e1 =>
              step11_G phi psi M1 M2 i j a1 c1 b1 e1)
    _ = sumN r (fun k => sumN r (fun k' => sumN s (fun l => sumN s (fun l' =>
            (sumN d (fun i => phi i k * phi i k')) * M1 k l *
              (sumN d (fun j => psi j l * psi j l')) * M2 k' l')))) := by
          apply sumN_ext
          intro k _
          apply sumN_ext
          intro k' _
          apply sumN_ext
          intro l _
          apply sumN_ext
          intro l' _
          exact step11_factor_inner d phi psi M1 M2 k l k' l'

private lemma step11_weights_sum (R : ℕ) (u : ℕ → ℝ) (h : sumN R u ≠ 0) :
    sumN R (fun q => u q / sumN R u) = 1 := by
  have h1 : sumN R (fun q => u q / sumN R u) =
      sumN R (fun q => (1 / sumN R u) * u q) := by
    apply sumN_ext
    intro q _
    calc
      u q / sumN R u = u q * (sumN R u)⁻¹ := by rw [div_eq_mul_inv]
      _ = (sumN R u)⁻¹ * u q := by rw [mul_comm]
      _ = (1 / sumN R u) * u q := by rw [one_div]
  rw [h1]
  rw [sumN_scale_l R (1 / sumN R u) u]
  rw [one_div]
  exact inv_mul_cancel₀ h

theorem v0040_ngq_step11_cramer_quenched_and_gram_isometry
    (R d r s : ℕ) (u : ℕ → ℝ) (hu : sumN R u ≠ 0)
    (phi psi M1 M2 : Mat) :
    (sumN R (fun q => u q / sumN R u) = 1) ∧
    (step11_frob d r s phi psi M1 M2 = step11_gramRHS d r s phi psi M1 M2) := by
  constructor
  · exact step11_weights_sum R u hu
  · exact step11_gram_eq d r s phi psi M1 M2

end V0040Cert
