Require Import List Arith Lia.
Require Import Grind47h.

(* Factored list identities for the PX2A steps of           *)
(* CASCADE79 whose produced (1, 2)s merge into a spine      *)
(* repeat of length > 175000 (auto-detected by gen79.py).   *)
Lemma E79ssaX : 77683979725724 = 1048576 * 74085216 + 273308.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT79ssaX : 273308 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D79ssaX : 77683979725724 / 1048576 = 74085216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT79ssaX E79ssaX). Qed.
Lemma M79ssaX : 77683979725724 mod 1048576 = 273308.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT79ssaX E79ssaX). Qed.
Lemma E79ssaY : 77683979725722 = 1048576 * 74085216 + 273306.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT79ssaY : 273306 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D79ssaY : 77683979725722 / 1048576 = 74085216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT79ssaY E79ssaY). Qed.
Lemma M79ssaY : 77683979725722 mod 1048576 = 273306.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT79ssaY E79ssaY). Qed.
Lemma E79ssa : 273306 + 2 = 273308.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM79ssa : 77683979725724 = S (S 77683979725722).
Proof.
  rewrite <- (ADD2S 77683979725722).
  rewrite (Nat.div_mod_eq 77683979725724 1048576) at 1.
  rewrite D79ssaX, M79ssaX.
  rewrite (Nat.div_mod_eq 77683979725722 1048576).
  rewrite D79ssaY, M79ssaY.
  rewrite <- Nat.add_assoc.
  rewrite (E79ssa).
  reflexivity.
Qed.
Lemma REP79a : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 77683979725722 ++ w
  = (1, 1) :: repeat (1, 2) 77683979725724 ++ w.
Proof. intro w. rewrite NUM79ssa. reflexivity. Qed.
Lemma NUM79ta1 : 53051626465216 = S (S (S 53051626465213)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM79ta2 : 10106216237377 = S 10106216237376.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM79ta3 : 53051626465214 = S 53051626465213.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E79ssbX : 10106216237377 = 1048576 * 9638038 + 903489.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT79ssbX : 903489 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D79ssbX : 10106216237377 / 1048576 = 9638038.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT79ssbX E79ssbX). Qed.
Lemma M79ssbX : 10106216237377 mod 1048576 = 903489.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT79ssbX E79ssbX). Qed.
Lemma E79ssbY : 10106216237375 = 1048576 * 9638038 + 903487.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT79ssbY : 903487 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D79ssbY : 10106216237375 / 1048576 = 9638038.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT79ssbY E79ssbY). Qed.
Lemma M79ssbY : 10106216237375 mod 1048576 = 903487.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT79ssbY E79ssbY). Qed.
Lemma E79ssb : 903487 + 2 = 903489.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM79ssb : 10106216237377 = S (S 10106216237375).
Proof.
  rewrite <- (ADD2S 10106216237375).
  rewrite (Nat.div_mod_eq 10106216237377 1048576) at 1.
  rewrite D79ssbX, M79ssbX.
  rewrite (Nat.div_mod_eq 10106216237375 1048576).
  rewrite D79ssbY, M79ssbY.
  rewrite <- Nat.add_assoc.
  rewrite (E79ssb).
  reflexivity.
Qed.
Lemma REP79b : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 10106216237375 ++ w
  = (1, 1) :: repeat (1, 2) 10106216237377 ++ w.
Proof. intro w. rewrite NUM79ssb. reflexivity. Qed.
Lemma NUM79tb1 : 2233776158023 = S (S (S 2233776158020)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM79tb2 : 1436775402621 = S 1436775402620.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM79tb3 : 2233776158021 = S 2233776158020.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
