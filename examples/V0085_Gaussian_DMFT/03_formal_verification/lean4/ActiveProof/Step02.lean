import DMFTFoundations

noncomputable section

namespace V0085Cert

open DMFTFoundations

theorem v0085_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (N M : ℕ)
    (gamma sig_pi rho Delta R_act fstar kc a b_mu : ℝ)
    (phi psi : ℕ → Vec) (P3 : Param3) (w_R v : Vec)
    (s s_next : ℕ)
    (hkc : kc = 1)
    (hR : R_act = a - proj_V M psi P3.p_pi s) :
    (dirac_eval t1
      (fun y1 => dirac_eval (t2 y1)
        (fun y2 => dirac_eval (t3 y1 y2)
          (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P3.p_w s_next -
        proj_V N phi P3.p_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - P3.p_w j) (phi s) +
          gamma * dot N P3.p_w (phi s_next))) ∧
    (dot N (fun j => kc * rho * Delta * phi s j) v =
      rho * Delta * dot N (phi s) v) ∧
    (dot M (fun j => fstar * force_pi sig_pi rho Delta R_act * psi s j) v =
      (fstar * (rho * Delta * R_act / (sig_pi ^ 2))) *
        dot M (psi s) v) ∧
    (R_act =
      a - (Real.sqrt (M : ℝ))⁻¹ * dot M P3.p_pi (psi s)) ∧
    ((b_mu + proj_V M psi P3.p_mu s) - proj_V M psi P3.p_pi s =
      b_mu + (Real.sqrt (M : ℝ))⁻¹ * dot M P3.p_mu (psi s) -
        (Real.sqrt (M : ℝ))⁻¹ * dot M P3.p_pi (psi s)) := by
  have hdirac :
      dirac_eval t1
        (fun y1 => dirac_eval (t2 y1)
          (fun y2 => dirac_eval (t3 y1 y2)
            (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1)) := by
    calc
      dirac_eval t1
        (fun y1 => dirac_eval (t2 y1)
          (fun y2 => dirac_eval (t3 y1 y2)
            (fun y3 => G y1 y2 y3)))
          = dirac_eval (t3 t1 (t2 t1))
              (fun y3 => G t1 (t2 t1) y3) := by
              exact eq06_dirac_embedding_elimination t1 t2
                (fun y1 y2 => dirac_eval (t3 y1 y2)
                  (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := by
              rfl
  have htd :
      proj_V N phi w_R s + gamma * proj_V N phi P3.p_w s_next -
        proj_V N phi P3.p_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - P3.p_w j) (phi s) +
          gamma * dot N P3.p_w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi P3.p_w w_R s s_next
  have hfw :
      dot N (fun j => kc * rho * Delta * phi s j) v =
      rho * Delta * dot N (phi s) v := by
    calc
      dot N (fun j => kc * rho * Delta * phi s j) v
          = (kc * rho * Delta) * dot N (phi s) v := by
              exact dot_scale_l N (kc * rho * Delta) (phi s) v
      _ = (rho * Delta) * dot N (phi s) v := by
              rw [hkc]
              ring
  have hfpi :
      dot M (fun j => fstar * force_pi sig_pi rho Delta R_act * psi s j) v =
      (fstar * (rho * Delta * R_act / (sig_pi ^ 2))) *
        dot M (psi s) v := by
    calc
      dot M (fun j => fstar * force_pi sig_pi rho Delta R_act * psi s j) v
          = (fstar * force_pi sig_pi rho Delta R_act) *
              dot M (psi s) v := by
              exact dot_scale_l M (fstar * force_pi sig_pi rho Delta R_act)
                (psi s) v
      _ = (fstar * (rho * Delta * R_act / (sig_pi ^ 2))) *
              dot M (psi s) v := by
              have hc :
                  fstar * force_pi sig_pi rho Delta R_act =
                  fstar * (rho * Delta * R_act / (sig_pi ^ 2)) := by
                unfold force_pi
                rfl
              exact congrArg (fun c : ℝ => c * dot M (psi s) v) hc
  have hres :
      R_act = a - (Real.sqrt (M : ℝ))⁻¹ * dot M P3.p_pi (psi s) := by
    rw [hR]
    rfl
  have htau :
      (b_mu + proj_V M psi P3.p_mu s) - proj_V M psi P3.p_pi s =
      b_mu + (Real.sqrt (M : ℝ))⁻¹ * dot M P3.p_mu (psi s) -
        (Real.sqrt (M : ℝ))⁻¹ * dot M P3.p_pi (psi s) := by
    unfold proj_V
    ring
  exact And.intro hdirac
    (And.intro htd
      (And.intro hfw
        (And.intro hfpi
          (And.intro hres htau))))

end V0085Cert
