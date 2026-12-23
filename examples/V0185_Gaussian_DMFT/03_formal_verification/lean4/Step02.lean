import DMFTFoundations

noncomputable section

namespace V0185Cert

open DMFTFoundations

theorem v0185_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 : Type*} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N M B : ℕ)
    (sqrtB sqrtN sqrtM : ℝ)
    (hsqrtB_sq : sqrtB ^ 2 = (B : ℝ))
    (hsqrtB_ne : sqrtB ≠ 0)
    (hsqrtN_ne : sqrtN ≠ 0)
    (hsqrtM_ne : sqrtM ≠ 0)
    (gamma sig_pi eta_w eta_pi : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (fstar rhoW DeltaW projW : ℕ → ℝ)
    (k0 rhoP DeltaP R psi : ℕ → ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (eta_w / (sqrtB * sqrtN) =
      sqrtB * (eta_w / ((B : ℝ) * sqrtN))) ∧
    ((eta_w / ((B : ℝ) * sqrtN)) *
        sumN B (fun b => fstar b * rhoW b * DeltaW b * projW b) =
      (eta_w * sumN B (fun b => fstar b * rhoW b * DeltaW b * projW b)) /
        ((B : ℝ) * sqrtN)) ∧
    (sumN B
        (fun b => k0 b * force_pi sig_pi (rhoP b) (DeltaP b) (R b) * psi b) =
      (sig_pi ^ 2)⁻¹ *
        sumN B (fun b => k0 b * rhoP b * DeltaP b * R b * psi b)) ∧
    ((eta_pi / ((B : ℝ) * sqrtM)) *
        sumN B
          (fun b => k0 b * force_pi sig_pi (rhoP b) (DeltaP b) (R b) * psi b) =
      (eta_pi / ((B : ℝ) * sqrtM)) *
        ((sig_pi ^ 2)⁻¹ *
          sumN B (fun b => k0 b * rhoP b * DeltaP b * R b * psi b))) := by
  have hdirac :
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
        G t1 (t2 t1) := by
    exact eq06_dirac_embedding_elimination t1 t2 G
  have htd :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hcouple :
      eta_w / (sqrtB * sqrtN) =
        sqrtB * (eta_w / ((B : ℝ) * sqrtN)) := by
    rw [← hsqrtB_sq]
    field_simp [hsqrtB_ne, hsqrtN_ne] <;> ring
  have hwforce :
      (eta_w / ((B : ℝ) * sqrtN)) *
          sumN B (fun b => fstar b * rhoW b * DeltaW b * projW b) =
        (eta_w * sumN B (fun b => fstar b * rhoW b * DeltaW b * projW b)) /
          ((B : ℝ) * sqrtN) := by
    ring
  have hpiforce :
      sumN B
          (fun b => k0 b * force_pi sig_pi (rhoP b) (DeltaP b) (R b) * psi b) =
        (sig_pi ^ 2)⁻¹ *
          sumN B (fun b => k0 b * rhoP b * DeltaP b * R b * psi b) := by
    have hpt : ∀ b, b < B →
        k0 b * force_pi sig_pi (rhoP b) (DeltaP b) (R b) * psi b =
          (sig_pi ^ 2)⁻¹ *
            (k0 b * rhoP b * DeltaP b * R b * psi b) := by
      intro b _
      unfold force_pi
      rw [div_eq_mul_inv]
      ring
    rw [sumN_ext B
          (fun b => k0 b * force_pi sig_pi (rhoP b) (DeltaP b) (R b) * psi b)
          (fun b => (sig_pi ^ 2)⁻¹ *
            (k0 b * rhoP b * DeltaP b * R b * psi b))
          hpt]
    exact sumN_scale_l B ((sig_pi ^ 2)⁻¹)
      (fun b => k0 b * rhoP b * DeltaP b * R b * psi b)
  have hpiactor :
      (eta_pi / ((B : ℝ) * sqrtM)) *
          sumN B
            (fun b => k0 b * force_pi sig_pi (rhoP b) (DeltaP b) (R b) * psi b) =
        (eta_pi / ((B : ℝ) * sqrtM)) *
          ((sig_pi ^ 2)⁻¹ *
            sumN B (fun b => k0 b * rhoP b * DeltaP b * R b * psi b)) := by
    rw [hpiforce]
  exact And.intro hdirac
    (And.intro htd
      (And.intro hcouple
        (And.intro hwforce
          (And.intro hpiforce hpiactor))))

end V0185Cert
