import DMFTFoundations

noncomputable section

namespace V0086Cert

open DMFTFoundations

theorem v0086_ngq_step05_trace_Q_parameters
    (N B : ℕ) (x kc ka : Vec) (Wb Ab : ℕ → Mat) :
    (1 / 2) * sumN B (fun b => sumN B (fun c => x b * x c *
      sumN N (fun i => dot N
        (fun j => kc b * Wb b i j + ka b * Ab b i j)
        (fun j => kc c * Wb c i j + ka c * Ab c i j))))
    =
    (1 / 2) * sumN B (fun b => sumN B (fun c => x b * x c *
      sumN N (fun i => sumN N (fun j =>
        (kc b * kc c) * (Wb b i j * Wb c i j) +
        (kc b * ka c) * (Wb b i j * Ab c i j) +
        (ka b * kc c) * (Ab b i j * Wb c i j) +
        (ka b * ka c) * (Ab b i j * Ab c i j))))) := by
  have hEq38 := eq38_learned_4sector_coupled_second_moment_expansion
    0 0 0 1 0 0 0 0 0 0 0 0 0 (by norm_num)
  have hsum :
      sumN B (fun b => sumN B (fun c => x b * x c *
        sumN N (fun i => dot N
          (fun j => kc b * Wb b i j + ka b * Ab b i j)
          (fun j => kc c * Wb c i j + ka c * Ab c i j))))
      =
      sumN B (fun b => sumN B (fun c => x b * x c *
        sumN N (fun i => sumN N (fun j =>
          (kc b * kc c) * (Wb b i j * Wb c i j) +
          (kc b * ka c) * (Wb b i j * Ab c i j) +
          (ka b * kc c) * (Ab b i j * Wb c i j) +
          (ka b * ka c) * (Ab b i j * Ab c i j))))) := by
    apply sumN_ext
    intro b hb
    apply sumN_ext
    intro c hc
    have hinner :
        sumN N (fun i => dot N
          (fun j => kc b * Wb b i j + ka b * Ab b i j)
          (fun j => kc c * Wb c i j + ka c * Ab c i j))
        =
        sumN N (fun i => sumN N (fun j =>
          (kc b * kc c) * (Wb b i j * Wb c i j) +
          (kc b * ka c) * (Wb b i j * Ab c i j) +
          (ka b * kc c) * (Ab b i j * Wb c i j) +
          (ka b * ka c) * (Ab b i j * Ab c i j))) := by
      apply sumN_ext
      intro i hi
      unfold dot
      dsimp only
      apply sumN_ext
      intro j hj
      ring
    rw [hinner]
  rw [hsum]

end V0086Cert
