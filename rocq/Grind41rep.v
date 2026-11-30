Require Import List Arith Lia.
Require Import Grind41h.

(* Factored list identities for the PX2A steps of           *)
(* CASCADE73 whose produced (1, 2)s merge into a spine      *)
(* repeat of length > 175000 (auto-detected by gen73.py).   *)
Lemma E73ssaX : 904006860902 = 1048576 * 862128 + 131174.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT73ssaX : 131174 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D73ssaX : 904006860902 / 1048576 = 862128.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT73ssaX E73ssaX). Qed.
Lemma M73ssaX : 904006860902 mod 1048576 = 131174.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT73ssaX E73ssaX). Qed.
Lemma E73ssaY : 904006860900 = 1048576 * 862128 + 131172.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT73ssaY : 131172 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D73ssaY : 904006860900 / 1048576 = 862128.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT73ssaY E73ssaY). Qed.
Lemma M73ssaY : 904006860900 mod 1048576 = 131172.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT73ssaY E73ssaY). Qed.
Lemma E73ssa : 131172 + 2 = 131174.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM73ssa : 904006860902 = S (S 904006860900).
Proof.
  rewrite <- (ADD2S 904006860900).
  rewrite (Nat.div_mod_eq 904006860902 1048576) at 1.
  rewrite D73ssaX, M73ssaX.
  rewrite (Nat.div_mod_eq 904006860900 1048576).
  rewrite D73ssaY, M73ssaY.
  rewrite <- Nat.add_assoc.
  rewrite (E73ssa).
  reflexivity.
Qed.
Lemma REP73a : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 904006860900 ++ w
  = (1, 1) :: repeat (1, 2) 904006860902 ++ w.
Proof. intro w. rewrite NUM73ssa. reflexivity. Qed.
Lemma NUM73ta1 : 658375001412 = S (S (S 658375001409)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM73ta2 : 145941053091 = S 145941053090.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM73ta3 : 658375001410 = S 658375001409.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E73ssbX : 145941053091 = 1048576 * 139180 + 245411.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT73ssbX : 245411 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D73ssbX : 145941053091 / 1048576 = 139180.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT73ssbX E73ssbX). Qed.
Lemma M73ssbX : 145941053091 mod 1048576 = 245411.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT73ssbX E73ssbX). Qed.
Lemma E73ssbY : 145941053089 = 1048576 * 139180 + 245409.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT73ssbY : 245409 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D73ssbY : 145941053089 / 1048576 = 139180.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT73ssbY E73ssbY). Qed.
Lemma M73ssbY : 145941053089 mod 1048576 = 245409.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT73ssbY E73ssbY). Qed.
Lemma E73ssb : 245409 + 2 = 245411.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM73ssb : 145941053091 = S (S 145941053089).
Proof.
  rewrite <- (ADD2S 145941053089).
  rewrite (Nat.div_mod_eq 145941053091 1048576) at 1.
  rewrite D73ssbX, M73ssbX.
  rewrite (Nat.div_mod_eq 145941053089 1048576).
  rewrite D73ssbY, M73ssbY.
  rewrite <- Nat.add_assoc.
  rewrite (E73ssb).
  reflexivity.
Qed.
Lemma REP73b : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 145941053089 ++ w
  = (1, 1) :: repeat (1, 2) 145941053091 ++ w.
Proof. intro w. rewrite NUM73ssb. reflexivity. Qed.
Lemma NUM73tb1 : 22294047517 = S (S (S 22294047514)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM73tb2 : 11347936802 = S 11347936801.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM73tb3 : 22294047515 = S 22294047514.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
