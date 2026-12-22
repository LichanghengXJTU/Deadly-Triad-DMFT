import DMFTFoundations

noncomputable section

namespace V0126Cert

open DMFTFoundations

theorem v0126_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (s : ℕ)
    (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec)
    (hw : ∀ j, w_vec j =
      inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hsum1 :
      sumN N (fun j => w_vec j * Phi s j) =
        sumN N (fun j =>
          inv_sN * (Phi s j *
            sumN S_cnt (fun u => Phi u j * c_w u))) := by
    apply sumN_ext
    intro j _hj
    rw [hw j]
    ring
  have hscale1 :
      sumN N (fun j =>
          inv_sN * (Phi s j *
            sumN S_cnt (fun u => Phi u j * c_w u))) =
        inv_sN * sumN N (fun j =>
          Phi s j * sumN S_cnt (fun u => Phi u j * c_w u)) :=
    sumN_scale_l N inv_sN
      (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))
  have hsum2 :
      sumN N (fun j =>
          Phi s j * sumN S_cnt (fun u => Phi u j * c_w u)) =
        sumN N (fun j => sumN S_cnt (fun u =>
          Phi s j * (Phi u j * c_w u))) := by
    apply sumN_ext
    intro j _hj
    exact (sumN_scale_l S_cnt (Phi s j)
      (fun u => Phi u j * c_w u)).symm
  have hcomm :
      sumN N (fun j => sumN S_cnt (fun u =>
          Phi s j * (Phi u j * c_w u))) =
        sumN S_cnt (fun u => sumN N (fun j =>
          Phi s j * (Phi u j * c_w u))) :=
    sumN_comm N S_cnt
      (fun j u => Phi s j * (Phi u j * c_w u))
  have hL :
      inv_sN * sumN N (fun j => w_vec j * Phi s j) =
        (inv_sN * inv_sN) *
          sumN S_cnt (fun u => sumN N (fun j =>
            Phi s j * (Phi u j * c_w u))) := by
    calc
      inv_sN * sumN N (fun j => w_vec j * Phi s j)
          = inv_sN * sumN N (fun j =>
              inv_sN * (Phi s j *
                sumN S_cnt (fun u => Phi u j * c_w u))) := by
            rw [hsum1]
      _ = inv_sN * (inv_sN * sumN N (fun j =>
              Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))) := by
            rw [hscale1]
      _ = (inv_sN * inv_sN) * sumN N (fun j =>
              Phi s j * sumN S_cnt (fun u => Phi u j * c_w u)) := by
            ring
      _ = (inv_sN * inv_sN) * sumN N (fun j =>
              sumN S_cnt (fun u =>
                Phi s j * (Phi u j * c_w u))) := by
            rw [hsum2]
      _ = (inv_sN * inv_sN) * sumN S_cnt (fun u =>
              sumN N (fun j =>
                Phi s j * (Phi u j * c_w u))) := by
            rw [hcomm]
  have hRterm : ∀ u,
      gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u =
        (inv_sN * inv_sN) *
          sumN N (fun j => Phi s j * (Phi u j * c_w u)) := by
    intro u
    unfold gram_from_Phi
    have hs :
        sumN N (fun j => Phi s j * (Phi u j * c_w u)) =
          sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
      apply sumN_ext
      intro j _hj
      ring
    rw [hs]
    rw [sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)]
    ring
  have hR :
      sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) =
        (inv_sN * inv_sN) *
          sumN S_cnt (fun u => sumN N (fun j =>
            Phi s j * (Phi u j * c_w u))) := by
    calc
      sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
          = sumN S_cnt (fun u =>
              (inv_sN * inv_sN) *
                sumN N (fun j =>
                  Phi s j * (Phi u j * c_w u))) := by
            apply sumN_ext
            intro u _hu
            exact hRterm u
      _ = (inv_sN * inv_sN) * sumN S_cnt (fun u =>
              sumN N (fun j =>
                Phi s j * (Phi u j * c_w u))) :=
            sumN_scale_l S_cnt (inv_sN * inv_sN)
              (fun u => sumN N (fun j =>
                Phi s j * (Phi u j * c_w u)))
  exact hL.trans hR.symm

end V0126Cert
