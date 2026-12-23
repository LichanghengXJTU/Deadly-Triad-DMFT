import DMFTFoundations

noncomputable section

namespace V0228Cert

open DMFTFoundations

theorem v0228_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc ka inv_sigpi2 : ℝ)
    (x fstar F rho delta Ract : Vec) :
    let c : Vec := fun b => fstar b * rho b * delta b
    let a : Vec := fun b => F b * rho b * delta b * Ract b * inv_sigpi2
    (kc ^ 2 * ((sumN B c) ^ 2
        + (sumN B (fun b => x b * c b)) ^ 2
        + sumN B (fun b => c b * c b))
      = kc ^ 2 * (sumN B (fun b => sumN B (fun b' =>
            (1 + x b * x b') * (c b * c b')))
          + sumN B (fun b => c b * c b))) ∧
    (ka ^ 2 * ((sumN B a) ^ 2
        + (sumN B (fun b => x b * a b)) ^ 2
        + sumN B (fun b => a b * a b))
      = ka ^ 2 * (sumN B (fun b => sumN B (fun b' =>
            (1 + x b * x b') * (a b * a b')))
          + sumN B (fun b => a b * a b))) ∧
    (kc * ka * ((sumN B c) * (sumN B a)
        + (sumN B (fun b => x b * c b)) * (sumN B (fun b => x b * a b))
        + sumN B (fun b => c b * a b))
      = kc * ka * (sumN B (fun b => sumN B (fun b' =>
            (1 + x b * x b') * (c b * a b')))
          + sumN B (fun b => c b * a b))) := by
  let c : Vec := fun b => fstar b * rho b * delta b
  let a : Vec := fun b => F b * rho b * delta b * Ract b * inv_sigpi2
  change
    (kc ^ 2 * ((sumN B c) ^ 2
        + (sumN B (fun b => x b * c b)) ^ 2
        + sumN B (fun b => c b * c b))
      = kc ^ 2 * (sumN B (fun b => sumN B (fun b' =>
            (1 + x b * x b') * (c b * c b')))
          + sumN B (fun b => c b * c b))) ∧
    (ka ^ 2 * ((sumN B a) ^ 2
        + (sumN B (fun b => x b * a b)) ^ 2
        + sumN B (fun b => a b * a b))
      = ka ^ 2 * (sumN B (fun b => sumN B (fun b' =>
            (1 + x b * x b') * (a b * a b')))
          + sumN B (fun b => a b * a b))) ∧
    (kc * ka * ((sumN B c) * (sumN B a)
        + (sumN B (fun b => x b * c b)) * (sumN B (fun b => x b * a b))
        + sumN B (fun b => c b * a b))
      = kc * ka * (sumN B (fun b => sumN B (fun b' =>
            (1 + x b * x b') * (c b * a b')))
          + sumN B (fun b => c b * a b)))
  have hprod : ∀ u v : Vec,
      sumN B (fun b => sumN B (fun b' => u b * v b')) =
        sumN B u * sumN B v := by
    intro u v
    have h1 : sumN B (fun b => sumN B (fun b' => u b * v b')) =
        sumN B (fun b => u b * sumN B v) := by
      apply sumN_ext
      intro b hb
      exact sumN_scale_l B (u b) v
    rw [h1]
    exact sumN_scale_r B (sumN B v) u
  have hkernel : ∀ u v : Vec,
      sumN B (fun b => sumN B (fun b' =>
            (1 + x b * x b') * (u b * v b'))) =
        sumN B u * sumN B v +
          sumN B (fun b => x b * u b) * sumN B (fun b => x b * v b) := by
    intro u v
    have hsplit :
        sumN B (fun b => sumN B (fun b' =>
            (1 + x b * x b') * (u b * v b'))) =
          sumN B (fun b => sumN B (fun b' => u b * v b')) +
            sumN B (fun b => sumN B (fun b' =>
              (x b * u b) * (x b' * v b'))) := by
      rw [← sumN_plus B
        (fun b => sumN B (fun b' => u b * v b'))
        (fun b => sumN B (fun b' => (x b * u b) * (x b' * v b')))]
      apply sumN_ext
      intro b hb
      rw [← sumN_plus B
        (fun b' => u b * v b')
        (fun b' => (x b * u b) * (x b' * v b'))]
      apply sumN_ext
      intro b' hb'
      ring
    rw [hsplit, hprod u v]
    rw [hprod (fun b => x b * u b) (fun b => x b * v b)]
  constructor
  · rw [hkernel c c]
    ring
  constructor
  · rw [hkernel a a]
    ring
  · rw [hkernel c a]

end V0228Cert
