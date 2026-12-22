import DMFTFoundations

noncomputable section

namespace V0030Cert

open DMFTFoundations

def Step05_invB2 (B : ℕ) : ℝ :=
  (1 / (B : ℝ)) ^ 2

def Step05_u (kc rho delta : ℕ → ℝ) (b : ℕ) : ℝ :=
  kc b * rho b * delta b

def Step05_v (ka rho delta Rk : ℕ → ℝ) (sig2 : ℝ) (b : ℕ) : ℝ :=
  ka b * rho b * delta b * Rk b / sig2

theorem v0030_ngq_step05_trace_Q_parameters
    (B : ℕ) (sig2 : ℝ) (hsig : sig2 ≠ 0)
    (kc ka rho delta Rk : ℕ → ℝ)
    (K : ℕ → ℕ → ℝ) :
    (Step05_invB2 B * blin B B K (Step05_u kc rho delta) (Step05_u kc rho delta) =
      Step05_invB2 B * sumN B (fun b => sumN B (fun c =>
        kc b * kc c * rho b * rho c * delta b * delta c * K b c))) ∧
    (Step05_invB2 B * blin B B K (Step05_v ka rho delta Rk sig2) (Step05_v ka rho delta Rk sig2) =
      Step05_invB2 B * sumN B (fun b => sumN B (fun c =>
        ka b * ka c * rho b * rho c * delta b * delta c *
          (Rk b * Rk c) / (sig2 * sig2) * K b c))) ∧
    (Step05_invB2 B * blin B B K (Step05_u kc rho delta)
        (Step05_v ka rho delta Rk sig2) =
      Step05_invB2 B * sumN B (fun b => sumN B (fun c =>
        kc b * ka c * rho b * rho c * delta b * delta c *
          Rk c / sig2 * K b c))) ∧
    (Step05_invB2 B * blin B B K (Step05_u kc rho delta) (Step05_u kc rho delta) +
      Step05_invB2 B * blin B B K (Step05_v ka rho delta Rk sig2) (Step05_v ka rho delta Rk sig2) +
      2 * (Step05_invB2 B * blin B B K (Step05_u kc rho delta)
        (Step05_v ka rho delta Rk sig2)) =
      Step05_invB2 B * sumN B (fun b => sumN B (fun c =>
        (kc b * kc c * rho b * rho c * delta b * delta c +
          ka b * ka c * rho b * rho c * delta b * delta c *
            (Rk b * Rk c) / (sig2 * sig2) +
          2 * (kc b * ka c * rho b * rho c * delta b * delta c *
            Rk c / sig2)) * K b c))) := by
  let invB2 : ℝ := Step05_invB2 B
  have hsig2 : sig2 * sig2 ≠ 0 := mul_ne_zero hsig hsig
  let F : ℕ → ℝ := fun b =>
    sumN B (fun c =>
      kc b * kc c * rho b * rho c * delta b * delta c * K b c)
  let G : ℕ → ℝ := fun b =>
    sumN B (fun c =>
      ka b * ka c * rho b * rho c * delta b * delta c *
        (Rk b * Rk c) / (sig2 * sig2) * K b c)
  let J : ℕ → ℝ := fun b =>
    sumN B (fun c =>
      kc b * ka c * rho b * rho c * delta b * delta c *
        Rk c / sig2 * K b c)
  let C : ℕ → ℝ := fun b =>
    sumN B (fun c =>
      (kc b * kc c * rho b * rho c * delta b * delta c +
        ka b * ka c * rho b * rho c * delta b * delta c *
          (Rk b * Rk c) / (sig2 * sig2) +
        2 * (kc b * ka c * rho b * rho c * delta b * delta c *
          Rk c / sig2)) * K b c)
  have hww :
      invB2 * blin B B K (Step05_u kc rho delta) (Step05_u kc rho delta) =
        invB2 * sumN B F := by
    unfold blin
    apply congrArg (fun z : ℝ => invB2 * z)
    apply sumN_ext
    intro b hb
    dsimp only [F]
    apply sumN_ext
    intro c hc
    unfold Step05_u
    ring
  have hpp :
      invB2 * blin B B K (Step05_v ka rho delta Rk sig2) (Step05_v ka rho delta Rk sig2) =
        invB2 * sumN B G := by
    unfold blin
    apply congrArg (fun z : ℝ => invB2 * z)
    apply sumN_ext
    intro b hb
    dsimp only [G]
    apply sumN_ext
    intro c hc
    unfold Step05_v
    field_simp [hsig, hsig2]
    ring
  have hwpi :
      invB2 * blin B B K (Step05_u kc rho delta) (Step05_v ka rho delta Rk sig2) =
        invB2 * sumN B J := by
    unfold blin
    apply congrArg (fun z : ℝ => invB2 * z)
    apply sumN_ext
    intro b hb
    dsimp only [J]
    apply sumN_ext
    intro c hc
    unfold Step05_u Step05_v
    field_simp [hsig, hsig2]
    ring
  have hsum : sumN B F + sumN B G + 2 * sumN B J = sumN B C := by
    calc
      sumN B F + sumN B G + 2 * sumN B J
          = sumN B (fun b => F b + G b) + 2 * sumN B J := by
              rw [← sumN_plus]
      _ = sumN B (fun b => F b + G b) + sumN B (fun b => 2 * J b) := by
              rw [← sumN_scale_l]
      _ = sumN B (fun b => (F b + G b) + 2 * J b) := by
              rw [← sumN_plus]
      _ = sumN B C := by
              apply sumN_ext
              intro b hb
              dsimp only [F, G, J, C]
              let fb : ℕ → ℝ := fun c =>
                kc b * kc c * rho b * rho c * delta b * delta c * K b c
              let gb : ℕ → ℝ := fun c =>
                ka b * ka c * rho b * rho c * delta b * delta c *
                  (Rk b * Rk c) / (sig2 * sig2) * K b c
              let jb : ℕ → ℝ := fun c =>
                kc b * ka c * rho b * rho c * delta b * delta c *
                  Rk c / sig2 * K b c
              let cb : ℕ → ℝ := fun c =>
                (kc b * kc c * rho b * rho c * delta b * delta c +
                  ka b * ka c * rho b * rho c * delta b * delta c *
                    (Rk b * Rk c) / (sig2 * sig2) +
                  2 * (kc b * ka c * rho b * rho c * delta b * delta c *
                    Rk c / sig2)) * K b c
              change sumN B fb + sumN B gb + 2 * sumN B jb = sumN B cb
              calc
                sumN B fb + sumN B gb + 2 * sumN B jb
                    = sumN B (fun c => fb c + gb c) + 2 * sumN B jb := by
                        rw [← sumN_plus]
                _ = sumN B (fun c => fb c + gb c) + sumN B (fun c => 2 * jb c) := by
                        rw [← sumN_scale_l]
                _ = sumN B (fun c => (fb c + gb c) + 2 * jb c) := by
                        rw [← sumN_plus]
                _ = sumN B cb := by
                        apply sumN_ext
                        intro c hc
                        dsimp only [fb, gb, jb, cb]
                        field_simp [hsig, hsig2]
                        ring
  have hcomb :
      invB2 * blin B B K (Step05_u kc rho delta) (Step05_u kc rho delta) +
        invB2 * blin B B K (Step05_v ka rho delta Rk sig2) (Step05_v ka rho delta Rk sig2) +
        2 * (invB2 * blin B B K (Step05_u kc rho delta)
          (Step05_v ka rho delta Rk sig2)) =
      invB2 * sumN B C := by
    rw [hww, hpp, hwpi]
    calc
      invB2 * sumN B F + invB2 * sumN B G + 2 * (invB2 * sumN B J)
          = invB2 * (sumN B F + sumN B G + 2 * sumN B J) := by
              ring
      _ = invB2 * sumN B C := by
              rw [hsum]
  exact ⟨hww, hpp, hwpi, hcomb⟩

end V0030Cert
