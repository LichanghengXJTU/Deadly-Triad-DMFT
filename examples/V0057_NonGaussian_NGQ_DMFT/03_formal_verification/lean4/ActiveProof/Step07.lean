import DMFTFoundations

noncomputable section

namespace V0057Cert

open DMFTFoundations

theorem v0057_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat)
    (w_vec c_w : Vec) (s : ℕ)
    (hdual : ∀ j, j < N →
      inv_sN * sumN S_cnt (fun u => Phi u j * c_w u) = w_vec j) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hfactor :
      sumN S_cnt (fun u =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
        = (inv_sN * inv_sN) *
            sumN S_cnt (fun u =>
              (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
    unfold gram_from_Phi
    rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
      (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u)]
    apply sumN_ext
    intro u hu
    ring
  have hinner :
      sumN S_cnt (fun u =>
        (sumN N (fun j => Phi s j * Phi u j)) * c_w u)
        = sumN S_cnt (fun u =>
          sumN N (fun j => (Phi s j * Phi u j) * c_w u)) := by
    apply sumN_ext
    intro u hu
    exact (sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)).symm
  have hcomm :
      sumN S_cnt (fun u =>
        sumN N (fun j => (Phi s j * Phi u j) * c_w u))
        = sumN N (fun j =>
          sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := by
    exact sumN_comm S_cnt N (fun u j => (Phi s j * Phi u j) * c_w u)
  have hphi :
      sumN N (fun j =>
        sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u))
        = sumN N (fun j =>
          Phi s j * sumN S_cnt (fun u => Phi u j * c_w u)) := by
    apply sumN_ext
    intro j hj
    rw [← sumN_scale_l S_cnt (Phi s j)
      (fun u => Phi u j * c_w u)]
    apply sumN_ext
    intro u hu
    ring
  have hdual_sum :
      inv_sN * sumN N (fun j =>
        Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))
        = sumN N (fun j => Phi s j * w_vec j) := by
    rw [← sumN_scale_l N inv_sN
      (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))]
    apply sumN_ext
    intro j hj
    have hdj := hdual j hj
    calc
      inv_sN * (Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))
          = Phi s j * (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) := by ring
      _ = Phi s j * w_vec j := by rw [hdj]
  have hswap :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j => Phi s j * w_vec j) := by
    apply sumN_ext
    intro j hj
    ring
  have hrhs :
      sumN S_cnt (fun u =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
        = (inv_sN * inv_sN) *
            sumN N (fun j =>
              Phi s j * sumN S_cnt (fun u => Phi u j * c_w u)) := by
    calc
      sumN S_cnt (fun u =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
          = (inv_sN * inv_sN) *
              sumN S_cnt (fun u =>
                (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := hfactor
      _ = (inv_sN * inv_sN) *
              sumN S_cnt (fun u =>
                sumN N (fun j => (Phi s j * Phi u j) * c_w u)) := by rw [hinner]
      _ = (inv_sN * inv_sN) *
              sumN N (fun j =>
                sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := by rw [hcomm]
      _ = (inv_sN * inv_sN) *
              sumN N (fun j =>
                Phi s j * sumN S_cnt (fun u => Phi u j * c_w u)) := by rw [hphi]
  have hfinal :
      (inv_sN * inv_sN) *
          sumN N (fun j =>
            Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))
        = inv_sN * sumN N (fun j => Phi s j * w_vec j) := by
    calc
      (inv_sN * inv_sN) *
          sumN N (fun j =>
            Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))
          = inv_sN * (inv_sN *
              sumN N (fun j =>
                Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))) := by ring
      _ = inv_sN * sumN N (fun j => Phi s j * w_vec j) := by rw [hdual_sum]
  rw [hrhs, hfinal, hswap]

end V0057Cert
