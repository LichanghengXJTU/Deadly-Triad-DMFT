import DMFTFoundations

noncomputable section

namespace V0131Cert

open DMFTFoundations

theorem v0131_ngq_step06_weighted_macro_split
    (N M B : ℕ) (hB : 0 < B)
    (F : ℕ → Vec) (H Lam : Vec)
    (hmean : ∀ a, a < 4 → sumN B (fun b => F b a) = (B : ℝ) * H a) :
    (1 / 2 : ℝ) * sumN B (fun b => dot 4 (F b) (F b)) +
      ((B : ℝ) * dot 4 Lam H - ((B : ℝ) / 2) * dot 4 Lam Lam) +
      sumN B (fun b => - dot 4 Lam (F b) + (1 / 2 : ℝ) * dot 4 Lam Lam -
        (1 / 2 : ℝ) * dot 4 H H)
    =
    sumN B (fun b => (1 / 2 : ℝ) *
      dot 4 (fun a => F b a - H a) (fun a => F b a - H a)) := by
  have sumN_const : ∀ (n : ℕ) (c : ℝ),
      sumN n (fun _ : ℕ => c) = (n : ℝ) * c := by
    intro n c
    induction n with
    | zero =>
        dsimp only [sumN]
        ring
    | succ n ih =>
        dsimp only [sumN]
        rw [ih]
        rw [Nat.cast_add, Nat.cast_one]
        ring
  have hdot_sub_r : ∀ (u v w : Vec),
      dot 4 u (fun a => v a - w a) = dot 4 u v - dot 4 u w := by
    intro u v w
    unfold dot
    rw [← sumN_minus 4 (fun a => u a * v a) (fun a => u a * w a)]
    apply sumN_ext
    intro a ha
    ring
  have hdot_comm : ∀ (u v : Vec), dot 4 u v = dot 4 v u := by
    intro u v
    unfold dot
    apply sumN_ext
    intro a ha
    ring
  have hsum_dot : ∀ (u : Vec),
      sumN B (fun b => dot 4 u (F b)) = (B : ℝ) * dot 4 u H := by
    intro u
    unfold dot
    rw [sumN_comm B 4 (fun b a => u a * F b a)]
    rw [← sumN_scale_l 4 (B : ℝ) (fun a => u a * H a)]
    apply sumN_ext
    intro a ha
    rw [sumN_scale_l B (u a) (fun b => F b a)]
    rw [hmean a ha]
    ring
  have hsum_F_H :
      sumN B (fun b => dot 4 (F b) H) = (B : ℝ) * dot 4 H H := by
    rw [← hsum_dot H]
    apply sumN_ext
    intro b hb
    exact hdot_comm (F b) H
  have hsum_neg : ∀ (g : ℕ → ℝ),
      sumN B (fun b => - g b) = - sumN B g := by
    intro g
    have hscale := sumN_scale_l B (-1 : ℝ) g
    have hext : sumN B (fun b => - g b) =
        sumN B (fun b => (-1 : ℝ) * g b) := by
      apply sumN_ext
      intro b hb
      ring
    rw [hext, hscale]
    ring
  have hsum_traj :
      sumN B (fun b => - dot 4 Lam (F b) + (1 / 2 : ℝ) * dot 4 Lam Lam -
        (1 / 2 : ℝ) * dot 4 H H)
      = -((B : ℝ) * dot 4 Lam H) + ((B : ℝ) / 2) * dot 4 Lam Lam -
        ((B : ℝ) / 2) * dot 4 H H := by
    rw [sumN_minus B
      (fun b => - dot 4 Lam (F b) + (1 / 2 : ℝ) * dot 4 Lam Lam)
      (fun _ => (1 / 2 : ℝ) * dot 4 H H)]
    rw [sumN_plus B
      (fun b => - dot 4 Lam (F b))
      (fun _ => (1 / 2 : ℝ) * dot 4 Lam Lam)]
    rw [hsum_neg (fun b => dot 4 Lam (F b))]
    rw [hsum_dot Lam]
    rw [sumN_const B ((1 / 2 : ℝ) * dot 4 Lam Lam)]
    rw [sumN_const B ((1 / 2 : ℝ) * dot 4 H H)]
    ring
  have hquad : ∀ (b : ℕ),
      dot 4 (fun a => F b a - H a) (fun a => F b a - H a)
      = dot 4 (F b) (F b) - 2 * dot 4 (F b) H + dot 4 H H := by
    intro b
    rw [dot_sub_l 4 (F b) H (fun a => F b a - H a)]
    rw [hdot_sub_r (F b) (F b) H]
    rw [hdot_sub_r H (F b) H]
    rw [hdot_comm H (F b)]
    ring
  have hS :
      sumN B (fun b => dot 4 (F b) (F b) - 2 * dot 4 (F b) H + dot 4 H H)
      = sumN B (fun b => dot 4 (F b) (F b)) -
        2 * sumN B (fun b => dot 4 (F b) H) + (B : ℝ) * dot 4 H H := by
    rw [sumN_plus B
      (fun b => dot 4 (F b) (F b) - 2 * dot 4 (F b) H)
      (fun _ => dot 4 H H)]
    rw [sumN_minus B
      (fun b => dot 4 (F b) (F b))
      (fun b => 2 * dot 4 (F b) H)]
    rw [sumN_scale_l B (2 : ℝ) (fun b => dot 4 (F b) H)]
    rw [sumN_const B (dot 4 H H)]
  have hfunquad :
      sumN B (fun b => dot 4 (fun a => F b a - H a) (fun a => F b a - H a))
      = sumN B (fun b => dot 4 (F b) (F b) - 2 * dot 4 (F b) H + dot 4 H H) := by
    apply sumN_ext
    intro b hb
    exact hquad b
  have hSGA :
      sumN B (fun b => (1 / 2 : ℝ) *
        dot 4 (fun a => F b a - H a) (fun a => F b a - H a))
      = (1 / 2 : ℝ) * sumN B (fun b => dot 4 (F b) (F b)) -
        ((B : ℝ) / 2) * dot 4 H H := by
    rw [sumN_scale_l B (1 / 2 : ℝ)
      (fun b => dot 4 (fun a => F b a - H a) (fun a => F b a - H a))]
    rw [hfunquad]
    rw [hS]
    rw [hsum_F_H]
    ring
  let _h12 := eq12_macro_action_three_part_split N M B
    ({ mat_pp := fun (_ : ℕ) (_ : ℕ) => (0 : ℝ),
       mat_pp' := fun (_ : ℕ) (_ : ℕ) => (0 : ℝ),
       mat_p'p' := fun (_ : ℕ) (_ : ℕ) => (0 : ℝ),
       mat_ppsi := fun (_ : ℕ) (_ : ℕ) => (0 : ℝ),
       mat_p'psi := fun (_ : ℕ) (_ : ℕ) => (0 : ℝ),
       mat_ss := fun (_ : ℕ) (_ : ℕ) => (0 : ℝ) } : KernelBlocks)
    (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ)
    (fun (_ : ℕ) => (0 : ℝ))
    ({ p_w := fun (_ : ℕ) => (0 : ℝ),
       p_pi := fun (_ : ℕ) => (0 : ℝ),
       p_mu := fun (_ : ℕ) => (0 : ℝ) } : Param3)
    ({ p_w := fun (_ : ℕ) => (0 : ℝ),
       p_pi := fun (_ : ℕ) => (0 : ℝ),
       p_mu := fun (_ : ℕ) => (0 : ℝ) } : Param3)
    (fun (_ : ℕ) => (0 : ℝ)) (fun (_ : ℕ) => (0 : ℝ))
    (fun (_ : ℕ) => (0 : ℝ)) (fun (_ : ℕ) => (0 : ℝ))
    (fun (_ : ℕ) => (0 : ℝ))
    ({ H_DD := (0 : ℝ), H_Dtau := (0 : ℝ), H_tautau := (0 : ℝ),
       U_wD := (0 : ℝ), U_wtau := (0 : ℝ), U_piD := (0 : ℝ),
       U_pitau := (0 : ℝ), U_muD := (0 : ℝ), U_mutau := (0 : ℝ),
       Q_ww := (0 : ℝ), Q_pipi := (0 : ℝ), Q_mumu := (0 : ℝ),
       Q_wpi := (0 : ℝ), Q_wmu := (0 : ℝ), Q_pimu := (0 : ℝ) } : CollectiveOP)
    ({ LH_DD := (0 : ℝ), LH_Dtau := (0 : ℝ), LH_tautau := (0 : ℝ),
       LU_wD := (0 : ℝ), LU_wtau := (0 : ℝ), LU_piD := (0 : ℝ),
       LU_pitau := (0 : ℝ), LU_muD := (0 : ℝ), LU_mutau := (0 : ℝ),
       LQ_ww := (0 : ℝ), LQ_pipi := (0 : ℝ), LQ_mumu := (0 : ℝ),
       LQ_wpi := (0 : ℝ), LQ_wmu := (0 : ℝ), LQ_pimu := (0 : ℝ) } : ConjugateOP)
    hB
  rw [hsum_traj, hSGA]
  ring

end V0131Cert
