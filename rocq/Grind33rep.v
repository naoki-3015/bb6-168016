Require Import List Arith Lia.
Require Import Grind33h.

(* Factored list identities for the PX2A steps of           *)
(* CASCADE65 whose produced (1, 2)s merge into a spine      *)
(* repeat of length > 175000 (auto-detected by gen65.py).   *)
Lemma E65ssaX : 2439552174 = 1048576 * 2326 + 564398.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT65ssaX : 564398 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D65ssaX : 2439552174 / 1048576 = 2326.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65ssaX E65ssaX). Qed.
Lemma M65ssaX : 2439552174 mod 1048576 = 564398.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65ssaX E65ssaX). Qed.
Lemma E65ssaY : 2439552172 = 1048576 * 2326 + 564396.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT65ssaY : 564396 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D65ssaY : 2439552172 / 1048576 = 2326.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65ssaY E65ssaY). Qed.
Lemma M65ssaY : 2439552172 mod 1048576 = 564396.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65ssaY E65ssaY). Qed.
Lemma E65ssa : 564396 + 2 = 564398.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM65ssa : 2439552174 = S (S 2439552172).
Proof.
  rewrite <- (ADD2S 2439552172).
  rewrite (Nat.div_mod_eq 2439552174 1048576) at 1.
  rewrite D65ssaX, M65ssaX.
  rewrite (Nat.div_mod_eq 2439552172 1048576).
  rewrite D65ssaY, M65ssaY.
  rewrite <- Nat.add_assoc.
  rewrite (E65ssa).
  reflexivity.
Qed.
Lemma REP65a : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2439552172 ++ w
  = (1, 1) :: repeat (1, 2) 2439552174 ++ w.
Proof. intro w. rewrite NUM65ssa. reflexivity. Qed.
Lemma NUM65ta1 : 1714721272 = S (S (S 1714721269)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM65ta2 : 335853941 = S 335853940.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM65ta3 : 1714721270 = S 1714721269.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E65ssbX : 335853941 = 1048576 * 320 + 309621.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT65ssbX : 309621 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D65ssbX : 335853941 / 1048576 = 320.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65ssbX E65ssbX). Qed.
Lemma M65ssbX : 335853941 mod 1048576 = 309621.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65ssbX E65ssbX). Qed.
Lemma E65ssbY : 335853939 = 1048576 * 320 + 309619.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT65ssbY : 309619 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D65ssbY : 335853939 / 1048576 = 320.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65ssbY E65ssbY). Qed.
Lemma M65ssbY : 335853939 mod 1048576 = 309619.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65ssbY E65ssbY). Qed.
Lemma E65ssb : 309619 + 2 = 309621.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM65ssb : 335853941 = S (S 335853939).
Proof.
  rewrite <- (ADD2S 335853939).
  rewrite (Nat.div_mod_eq 335853941 1048576) at 1.
  rewrite D65ssbX, M65ssbX.
  rewrite (Nat.div_mod_eq 335853939 1048576).
  rewrite D65ssbY, M65ssbY.
  rewrite <- Nat.add_assoc.
  rewrite (E65ssb).
  reflexivity.
Qed.
Lemma REP65b : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 335853939 ++ w
  = (1, 1) :: repeat (1, 2) 335853941 ++ w.
Proof. intro w. rewrite NUM65ssb. reflexivity. Qed.
Lemma NUM65tb1 : 68161605 = S (S (S 68161602)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM65tb2 : 37351354 = S 37351353.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM65tb3 : 68161603 = S 68161602.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
