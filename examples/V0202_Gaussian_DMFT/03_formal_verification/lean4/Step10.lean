import DMFTFoundations

noncomputable section
namespace V0202Cert
open DMFTFoundations

/- X and G below are separately centered charge and batch-increment rows.
   With normalized weights, the weighted products are covariance entries. -/
def Step10_push (D : ℕ) (L X : Mat) : Mat :=
  fun q i => sumN D (fun j => L i j * X q j)
def Step10_moment (Q : ℕ) (w : Vec) (X Y : Mat) : Mat :=
  fun i k => sumN Q (fun q => w q * (X q i * Y q k))

theorem Step10_left (D Q : ℕ) (w : Vec) (L X Y : Mat) :
    Step10_moment Q w (Step10_push D L X) Y =
      mat_mul D L (Step10_moment Q w X Y) := by
  funext i k
  unfold Step10_moment Step10_push mat_mul
  trans sumN Q (fun q => sumN D (fun j => L i j * (w q * (X q j * Y q k))))
  · apply sumN_ext
    intro q _
    rw [← sumN_scale_r, ← sumN_scale_l]
    apply sumN_ext
    intro j _
    ring
  · rw [sumN_comm]
    apply sumN_ext
    intro j _
    rw [sumN_scale_l]

theorem Step10_right (D Q : ℕ) (w : Vec) (L X Y : Mat) :
    Step10_moment Q w X (Step10_push D L Y) =
      mat_mul D (Step10_moment Q w X Y) (mat_trans L) := by
  funext i k
  unfold Step10_moment Step10_push mat_mul mat_trans
  trans sumN Q (fun q => sumN D (fun j => w q * (X q i * Y q j) * L k j))
  · apply sumN_ext
    intro q _
    rw [← sumN_scale_l, ← sumN_scale_l]
    apply sumN_ext
    intro j _
    ring
  · rw [sumN_comm]
    apply sumN_ext
    intro j _
    rw [sumN_scale_r]

theorem Step10_transpose (Q : ℕ) (w : Vec) (X Y : Mat) :
    Step10_moment Q w Y X = mat_trans (Step10_moment Q w X Y) := by
  funext i k
  unfold Step10_moment mat_trans
  apply sumN_ext
  intro q _
  ring

theorem Step10_residual :
  ∀ (D i k : ℕ) (L J P C GG : Mat) (scale : ℝ),
    (∀ r s, (r < D) → (s < D) → P r s = P s r) →
    let T := mat_add L J;
    let defect := mat_sub (mat_scale scale C) (mat_mul D P (mat_trans J));
    let Sigma := mat_add (mat_sub (mat_scale scale GG) (mat_mul D (mat_mul D J P) (mat_trans J)))
                  (mat_add (mat_mul D L defect) (mat_mul D (mat_trans defect) (mat_trans L)));
    mat_mul D (mat_mul D L P) (mat_trans L) i k +
      scale * (mat_mul D L C i k + mat_mul D (mat_trans C) (mat_trans L) i k + GG i k) =
    mat_mul D (mat_mul D T P) (mat_trans T) i k + Sigma i k := by
  intro D i k L J P C GG scale hsym
  let T := mat_add L J
  let defect := mat_sub (mat_scale scale C) (mat_mul D P (mat_trans J))
  have hleft : mat_mul D L defect i k =
       scale * mat_mul D L C i k - mat_mul D (mat_mul D L P) (mat_trans J) i k := by
    have hassoc : mat_mul D L (mat_mul D P (mat_trans J)) i k =
                  mat_mul D (mat_mul D L P) (mat_trans J) i k :=
        mat_mul_assoc_sum D D L P (mat_trans J) i k
    rw [← hassoc]
    unfold defect mat_mul mat_sub mat_scale
    rw [← sumN_scale_l, ← sumN_minus]
    apply sumN_ext
    intro a _
    ring
  have hright : mat_mul D (mat_trans defect) (mat_trans L) i k =
       scale * mat_mul D (mat_trans C) (mat_trans L) i k -
       mat_mul D (mat_mul D J P) (mat_trans L) i k := by
    unfold defect mat_trans mat_sub mat_scale mat_mul
    rw [← sumN_scale_l, ← sumN_minus]
    apply sumN_ext
    intro a ha
    have htr : sumN D (fun b => P a b * J i b) = sumN D (fun b => J i b * P b a) := by
      apply sumN_ext
      intro b hb
      rw [hsym a b ha hb]
      ring
    dsimp only
    rw [htr]
    ring
  have hsum : mat_mul D T P = mat_add (mat_mul D L P) (mat_mul D J P) := by
    funext a b
    exact mat_mul_add_l D L J P a b
  have htr : mat_trans T = mat_add (mat_trans L) (mat_trans J) := rfl
  dsimp only
  unfold T at hsum htr
  rw [hsum, htr, mat_mul_add_l, mat_mul_add_r, mat_mul_add_r]
  unfold defect at hleft hright
  rw [show ∀ (A B : Mat), mat_add A B i k = A i k + B i k from fun _ _ => rfl,
      show ∀ (A B : Mat), mat_add A B i k = A i k + B i k from fun _ _ => rfl, hleft, hright]
  unfold mat_sub mat_scale
  ring


theorem Step10_stationary :
  ∀ (S j : ℕ) (P dP : Mat) (q dq p0 : Vec),
    j < S → sumN S dq = 0 →
    dq j = sumN S (fun k => dP k j * q k + P k j * dq k) →
    sumN S (fun k => (mat_id j k - P k j + p0 j) * dq k) =
    sumN S (fun k => dP k j * q k) := by
  intro S j P dP q dq p0 hj hm h
  have hid : sumN S (fun k => mat_id j k * dq k) = dq j :=
    mat_mul_id_l S (fun k _ => dq k) j j hj
  rw [sumN_plus] at h
  trans sumN S (fun k => mat_id j k * dq k) -
        sumN S (fun k => P k j * dq k) + p0 j * sumN S dq
  · rw [← sumN_minus, ← sumN_scale_l, ← sumN_plus]
    apply sumN_ext
    intro k _
    ring
  · rw [hid, h, hm]
    ring

theorem Step10_quotients :
  ∀ (q dq base d dd : ℝ), q ≠ 0 →
    let interest := base/q
    let exact := d/q
    dq*interest + q*(-interest*dq/q) = 0 ∧
    dq*exact + q*((dd-exact*dq)/q) = dd := by
  intro q dq base d dd hq
  dsimp only
  constructor <;> field_simp <;> ring

theorem Step10_path_score :
  ∀ (B : ℕ) (q dq edge score W dW : Vec) (G dG : ℝ),
    (∀ b, q b ≠ 0) → dW 0 = 0 →
    (∀ b, W (b+1) = W b * q b * edge b) →
    (∀ b, dW (b+1) = dW b * q b * edge b +
      W b * (dq b * edge b + q b * (edge b * score b))) →
    dG * W B + G * dW B =
    W B * (dG + G * sumN B (fun b => dq b / q b + score b)) := by
  intro B q dq edge score W dW G dG hq h0 hw hd
  have h : dW B = W B * sumN B (fun b => dq b / q b + score b) := by
    induction B with
    | zero => simp [h0, sumN]
    | succ b ih =>
      rw [hd b, hw b, ih]
      simp only [sumN]
      have hn := hq b
      field_simp
      ring
  rw [h]
  ring

theorem Step10_product_batch :
  ∀ (B R i k : ℕ) (p : Vec) (g : Mat), 0 < B →
    let diag := sumN R (fun a => p a * (g a i * g a k))
    let off := sumN R (fun a => sumN R (fun c => (p a * g a i) * (p c * g c k)))
    let u := fun j => sumN R (fun a => p a * g a j)
    (∀ b c : ℕ, (if b = c then diag else off) =
        u i * u k + mat_id b c * (diag - u i * u k)) ∧
    sumN B (fun b => sumN B (fun c => if b = c then diag else off)) / (B : ℝ)^2 =
        diag / (B : ℝ) + ((B : ℝ) - 1) * (u i * u k) / (B : ℝ) := by
  intro B R i k p g hB
  dsimp only
  rw [← sumN_mul_prod]
  constructor
  · intro b c
    unfold mat_id kronecker_nat
    by_cases h : b = c <;> simp [h] <;> ring
  · rw [sumN_diag_offdiag]
    have hb : (B : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hB)
    field_simp
    ring

theorem Step10_center_batch :
  ∀ (S : ℕ) (p diag pair : Vec) (B meanprod : ℝ), 0 < B →
    sumN S (fun x => p x * (diag x / B + (B-1)*pair x/B)) - meanprod =
    sumN S (fun x => p x * ((diag x - pair x) / B)) + (sumN S (fun x => p x * pair x) - meanprod) := by
  intro S p diag pair B meanprod hB
  rw [← add_sub_assoc, ← sumN_plus]
  congr 1
  apply sumN_ext
  intro x _
  field_simp
  ring

theorem v0202_step10_closed_macro_evolution_and_symmetry :
  (∀ etaPi etaMu lam x y g h : ℝ,
    let a := (1-etaPi*lam)*x + etaPi*lam*y;
    let b := etaMu*x + (1-etaMu)*y;
    (a+g)*(b+h) = a*b + a*h + g*b + g*h ∧
    (a+g)*(b+0) = a*b + g*b ∧
    (a+g)^2 = a^2 + 2*a*g + g^2) ∧
  (∀ etaPi etaMu lam x y g mx my mg : ℝ,
    ((1-etaPi*lam)*x+etaPi*lam*y+g) - ((1-etaPi*lam)*mx+etaPi*lam*my+mg) =
       (1-etaPi*lam)*(x-mx)+etaPi*lam*(y-my)+(g-mg) ∧
    (etaMu*x+(1-etaMu)*y) - (etaMu*mx+(1-etaMu)*my) =
       etaMu*(x-mx)+(1-etaMu)*(y-my)) ∧
  (∀ (D Q i k : ℕ) (w : Vec) (L X G : Mat) (scale : ℝ),
    let Y := Step10_push D L X;
    scale * Step10_moment Q w (mat_add Y G) (mat_add Y G) i k =
      scale * mat_mul D (mat_mul D L (Step10_moment Q w X X)) (mat_trans L) i k +
      scale * (mat_mul D L (Step10_moment Q w X G) i k +
        mat_mul D (mat_trans (Step10_moment Q w X G)) (mat_trans L) i k +
        Step10_moment Q w G G i k)) ∧
  (∀ (D B q i k : ℕ) (L X g : Mat), (0 < B) →
    let c_start := Step10_push D L X q;
    let h_step := fun b r => g b r / (B : ℝ);
    let C_B := acc_prefix B h_step;
    (c_start i + C_B i) * (c_start k + C_B k) =
      c_start i * c_start k + c_start i * C_B k + C_B i * c_start k +
      sumN B (fun b => acc_prefix b h_step i * h_step b k +
                       h_step b i * acc_prefix b h_step k + h_step b i * h_step b k)) ∧
  (∀ (L J : Mat),
    let A := mat_sub (mat_add L J) mat_id;
    mat_add mat_id A = mat_add L J) ∧
  (∀ (D i k : ℕ) (L J P C GG : Mat) (scale : ℝ),
    (∀ r s, (r < D) → (s < D) → P r s = P s r) →
    let T := mat_add L J;
    let defect := mat_sub (mat_scale scale C) (mat_mul D P (mat_trans J));
    let Sigma := mat_add (mat_sub (mat_scale scale GG) (mat_mul D (mat_mul D J P) (mat_trans J)))
                  (mat_add (mat_mul D L defect) (mat_mul D (mat_trans defect) (mat_trans L)));
    mat_mul D (mat_mul D L P) (mat_trans L) i k +
      scale * (mat_mul D L C i k + mat_mul D (mat_trans C) (mat_trans L) i k + GG i k) =
    mat_mul D (mat_mul D T P) (mat_trans T) i k + Sigma i k) ∧
  (∀ (S j : ℕ) (P dP : Mat) (q dq p0 : Vec),
    j < S → sumN S dq = 0 →
    dq j = sumN S (fun k => dP k j * q k + P k j * dq k) →
    sumN S (fun k => (mat_id j k - P k j + p0 j) * dq k) =
    sumN S (fun k => dP k j * q k)) ∧
  (∀ (q dq base d dd : ℝ), q ≠ 0 →
    let interest := base/q
    let exact := d/q
    dq*interest + q*(-interest*dq/q) = 0 ∧
    dq*exact + q*((dd-exact*dq)/q) = dd) ∧
  (∀ (B : ℕ) (q dq edge score W dW : Vec) (G dG : ℝ),
    (∀ b, q b ≠ 0) → dW 0 = 0 →
    (∀ b, W (b+1) = W b * q b * edge b) →
    (∀ b, dW (b+1) = dW b * q b * edge b +
      W b * (dq b * edge b + q b * (edge b * score b))) →
    dG * W B + G * dW B =
    W B * (dG + G * sumN B (fun b => dq b / q b + score b))) ∧
  (∀ (B R i k : ℕ) (p : Vec) (g : Mat), 0 < B →
    let diag := sumN R (fun a => p a * (g a i * g a k))
    let off := sumN R (fun a => sumN R (fun c => (p a * g a i) * (p c * g c k)))
    let u := fun j => sumN R (fun a => p a * g a j)
    (∀ b c : ℕ, (if b = c then diag else off) =
        u i * u k + mat_id b c * (diag - u i * u k)) ∧
    sumN B (fun b => sumN B (fun c => if b = c then diag else off)) / (B : ℝ)^2 =
        diag / (B : ℝ) + ((B : ℝ) - 1) * (u i * u k) / (B : ℝ)) ∧
  (∀ (S : ℕ) (p diag pair : Vec) (B meanprod : ℝ), 0 < B →
    sumN S (fun x => p x * (diag x / B + (B-1)*pair x/B)) - meanprod =
    sumN S (fun x => p x * ((diag x - pair x) / B)) + (sumN S (fun x => p x * pair x) - meanprod)) ∧
  (∀ (D B : ℕ) (P A Q1 : Mat) (bbar : Vec) (i k : ℕ)
    (_hB : 0 < B) (_hi : i < D) (_hk : k < D)
    (_hsym : ∀ r s, r < D → s < D → P r s = P s r),
    let B_r   := (B : ℝ)
    let R_mat := mat_mul D P (mat_trans A)
    let APA   := mat_mul D (mat_mul D A P) (mat_trans A)
    let bbT   := mat_outer bbar bbar
    let I_p_A := mat_add mat_id A
    let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s)
    (P i k + R_mat i k + mat_trans R_mat i k
     + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
     mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) ∧
    (B = 1 →
     mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
     P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k)) ∧
  (∀ (D : ℕ) (P A_dyn Sigma_step : Mat) (i k : ℕ)
    (_hi : i < D) (_hk : k < D)
    (_hsymP : ∀ r s, r < D → s < D → P r s = P s r)
    (_hsymS : ∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r),
    let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step
    mat_trans P_next i k = P_next i k) ∧
  (∀ (S_cnt : ℕ) (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat) (i k : ℕ)
    (_hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1),
    let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)
    sumN S_cnt (fun s =>
      p0 s * (W0 s i k + mu0 s i * mu0 s k) +
      p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
    sumN S_cnt (fun s =>
      p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) +
      p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k)))) ∧
  (∀ (S_cnt N : ℕ) (inv_N : ℝ) (Phi Psi M1 M2 : Mat),
    let P1 := span_cov_rect_base S_cnt N inv_N Phi Psi M1;
    let P2 := span_cov_rect_base S_cnt N inv_N Phi Psi M2;
    let K_L := gram_from_Phi N inv_N Phi;
    let K_R := gram_from_Phi N inv_N Psi;
    frob_inner N P1 P2 =
     sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
       sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
         K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, Step10_residual, ?_⟩
  · intro etaPi etaMu lam x y g h
    dsimp only
    exact ⟨by ring, by ring, by ring⟩
  · intro etaPi etaMu lam x y g mx my mg
    exact ⟨by ring, by ring⟩
  · intro D Q i k w L X G scale
    let Y := Step10_push D L X
    have H : Step10_moment Q w (mat_add Y G) (mat_add Y G) i k =
               Step10_moment Q w Y Y i k + Step10_moment Q w Y G i k +
               Step10_moment Q w G Y i k + Step10_moment Q w G G i k := by
      unfold Step10_moment mat_add
      rw [← sumN_plus, ← sumN_plus, ← sumN_plus]
      apply sumN_ext
      intro q _
      ring
    dsimp only
    unfold Y at H
    rw [H, Step10_right, Step10_left, Step10_left, Step10_right, Step10_transpose Q w X G]
    ring
  · intro D B q i k L X g _
    exact eq37_markov_intra_batch_forward_backward_bridge_identity B
      (Step10_push D L X q) (fun b r => g b r / (B : ℝ)) i k
  · intro L J
    dsimp only
    funext a b
    unfold mat_add mat_sub
    ring
  · refine ⟨Step10_stationary, Step10_quotients, Step10_path_score, Step10_product_batch, Step10_center_batch, ?_⟩
    refine ⟨eq30_macroscopic_noise_covariance_evolution_equivalence,
      eq45_closed_canonical_covariance_lyapunov_symmetry,
      eq34_two_phase_state_conditional_total_covariance, ?_⟩
    intro S_cnt N inv_N Phi Psi M1 M2
    exact (eq48_quenched_quantile_damping_bessel_and_rect_gram 2 S_cnt N
      (fun _ => 0) (fun _ => 0) 1 1 inv_N Phi Psi M1 M2 (by decide)).2.2.2

end V0202Cert
