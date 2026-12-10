import DMFTFoundations

noncomputable section
namespace V0007Cert

open DMFTFoundations

theorem v0007_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N M : ℕ) (B gamma eta_w eta_pi eta_mu : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (c_w c_pi c_mu k_w k_pi k_mu : ℝ)
    (F_w F_pi F_mu i_sp rho f_s f_sp : ℝ)
    (hB : 0 < B)
    (hN : 0 < (N : ℝ)) (hM : 0 < (M : ℝ))
    (hc_w : c_w = eta_w / (B * Real.sqrt (N : ℝ)))
    (hc_pi : c_pi = eta_pi / (B * Real.sqrt (M : ℝ)))
    (hc_mu : c_mu = eta_mu / (B * Real.sqrt (M : ℝ)))
    (hk_w : k_w = Real.sqrt B * c_w)
    (hk_pi : k_pi = Real.sqrt B * c_pi)
    (hk_mu : k_mu = Real.sqrt B * c_mu) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
        G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (Real.sqrt B * (k_w * F_w + k_pi * F_pi + k_mu * F_mu) =
        (eta_w / Real.sqrt (N : ℝ)) * F_w +
          (eta_pi / Real.sqrt (M : ℝ)) * F_pi +
          (eta_mu / Real.sqrt (M : ℝ)) * F_mu) ∧
    (i_sp + gamma * rho * f_s - f_sp = (i_sp - f_sp) + gamma * rho * f_s) := by
  have hdirac :
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
        G t1 (t2 t1) := by
    simpa using eq06_dirac_embedding_elimination t1 t2 G
  have htd :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) := by
    simpa using eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hlearned :
      i_sp + gamma * rho * f_s - f_sp = (i_sp - f_sp) + gamma * rho * f_s := by
    ring
  have hforce :
      Real.sqrt B * (k_w * F_w + k_pi * F_pi + k_mu * F_mu) =
        (eta_w / Real.sqrt (N : ℝ)) * F_w +
          (eta_pi / Real.sqrt (M : ℝ)) * F_pi +
          (eta_mu / Real.sqrt (M : ℝ)) * F_mu := by
    have hscale (D : ℝ) (hD : 0 < D) (c k F eta : ℝ)
        (hc : c = eta / (B * Real.sqrt D))
        (hk : k = Real.sqrt B * c) :
        Real.sqrt B * (k * F) = (eta / Real.sqrt D) * F := by
      have hBne : B ≠ 0 := ne_of_gt hB
      have hDne : Real.sqrt D ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
      have hden : B * Real.sqrt D ≠ 0 := mul_ne_zero hBne hDne
      have hsq : Real.sqrt B * Real.sqrt B = B := by
        rw [← pow_two]
        exact Real.sq_sqrt (le_of_lt hB)
      calc
        Real.sqrt B * (k * F) = Real.sqrt B * ((Real.sqrt B * c) * F) := by rw [hk]
        _ = (Real.sqrt B * Real.sqrt B) * c * F := by ring
        _ = B * c * F := by rw [hsq]
        _ = B * (eta / (B * Real.sqrt D)) * F := by rw [hc]
        _ = (eta / Real.sqrt D) * F := by
          field_simp [hBne, hDne, hden]
          ring
    have hw : Real.sqrt B * (k_w * F_w) = (eta_w / Real.sqrt (N : ℝ)) * F_w :=
      hscale (N : ℝ) hN c_w k_w F_w eta_w hc_w hk_w
    have hp : Real.sqrt B * (k_pi * F_pi) = (eta_pi / Real.sqrt (M : ℝ)) * F_pi :=
      hscale (M : ℝ) hM c_pi k_pi F_pi eta_pi hc_pi hk_pi
    have hm : Real.sqrt B * (k_mu * F_mu) = (eta_mu / Real.sqrt (M : ℝ)) * F_mu :=
      hscale (M : ℝ) hM c_mu k_mu F_mu eta_mu hc_mu hk_mu
    calc
      Real.sqrt B * (k_w * F_w + k_pi * F_pi + k_mu * F_mu)
          = Real.sqrt B * (k_w * F_w) +
              Real.sqrt B * (k_pi * F_pi) +
              Real.sqrt B * (k_mu * F_mu) := by ring
      _ = (eta_w / Real.sqrt (N : ℝ)) * F_w +
            (eta_pi / Real.sqrt (M : ℝ)) * F_pi +
            (eta_mu / Real.sqrt (M : ℝ)) * F_mu := by
          rw [hw, hp, hm]
  exact And.intro hdirac (And.intro htd (And.intro hforce hlearned))

end V0007Cert
end
