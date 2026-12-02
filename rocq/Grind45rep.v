Require Import List Arith Lia.
Require Import Grind45h.

(* Factored list identities for the PX2A steps of           *)
(* CASCADE77 whose produced (1, 2)s merge into a spine      *)
(* repeat of length > 175000 (auto-detected by gen77.py).   *)
Lemma E77ssaX : 18687013175382 = 1048576 * 17821324 + 540758.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT77ssaX : 540758 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D77ssaX : 18687013175382 / 1048576 = 17821324.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77ssaX E77ssaX). Qed.
Lemma M77ssaX : 18687013175382 mod 1048576 = 540758.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77ssaX E77ssaX). Qed.
Lemma E77ssaY : 18687013175380 = 1048576 * 17821324 + 540756.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT77ssaY : 540756 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D77ssaY : 18687013175380 / 1048576 = 17821324.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77ssaY E77ssaY). Qed.
Lemma M77ssaY : 18687013175380 mod 1048576 = 540756.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77ssaY E77ssaY). Qed.
Lemma E77ssa : 540756 + 2 = 540758.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM77ssa : 18687013175382 = S (S 18687013175380).
Proof.
  rewrite <- (ADD2S 18687013175380).
  rewrite (Nat.div_mod_eq 18687013175382 1048576) at 1.
  rewrite D77ssaX, M77ssaX.
  rewrite (Nat.div_mod_eq 18687013175380 1048576).
  rewrite D77ssaY, M77ssaY.
  rewrite <- Nat.add_assoc.
  rewrite (E77ssa).
  reflexivity.
Qed.
Lemma REP77a : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 18687013175380 ++ w
  = (1, 1) :: repeat (1, 2) 18687013175382 ++ w.
Proof. intro w. rewrite NUM77ssa. reflexivity. Qed.
Lemma NUM77ta1 : 11684714049078 = S (S (S 11684714049075)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM77ta2 : 1959700014303 = S 1959700014302.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM77ta3 : 11684714049076 = S 11684714049075.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E77ssbX : 1959700014303 = 1048576 * 1868915 + 599263.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT77ssbX : 599263 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D77ssbX : 1959700014303 / 1048576 = 1868915.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77ssbX E77ssbX). Qed.
Lemma M77ssbX : 1959700014303 mod 1048576 = 599263.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77ssbX E77ssbX). Qed.
Lemma E77ssbY : 1959700014301 = 1048576 * 1868915 + 599261.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT77ssbY : 599261 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D77ssbY : 1959700014301 / 1048576 = 1868915.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77ssbY E77ssbY). Qed.
Lemma M77ssbY : 1959700014301 mod 1048576 = 599261.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77ssbY E77ssbY). Qed.
Lemma E77ssb : 599261 + 2 = 599263.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM77ssb : 1959700014303 = S (S 1959700014301).
Proof.
  rewrite <- (ADD2S 1959700014301).
  rewrite (Nat.div_mod_eq 1959700014303 1048576) at 1.
  rewrite D77ssbX, M77ssbX.
  rewrite (Nat.div_mod_eq 1959700014301 1048576).
  rewrite D77ssbY, M77ssbY.
  rewrite <- Nat.add_assoc.
  rewrite (E77ssb).
  reflexivity.
Qed.
Lemma REP77b : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1959700014301 ++ w
  = (1, 1) :: repeat (1, 2) 1959700014303 ++ w.
Proof. intro w. rewrite NUM77ssb. reflexivity. Qed.
Lemma NUM77tb1 : 325047868718 = S (S (S 325047868715)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM77tb2 : 54625962029 = S 54625962028.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM77tb3 : 325047868716 = S 325047868715.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E77sscX : 54625962029 = 1048576 * 52095 + 395309.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT77sscX : 395309 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D77sscX : 54625962029 / 1048576 = 52095.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77sscX E77sscX). Qed.
Lemma M77sscX : 54625962029 mod 1048576 = 395309.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77sscX E77sscX). Qed.
Lemma E77sscY : 54625962027 = 1048576 * 52095 + 395307.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT77sscY : 395307 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D77sscY : 54625962027 / 1048576 = 52095.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77sscY E77sscY). Qed.
Lemma M77sscY : 54625962027 mod 1048576 = 395307.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77sscY E77sscY). Qed.
Lemma E77ssc : 395307 + 2 = 395309.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM77ssc : 54625962029 = S (S 54625962027).
Proof.
  rewrite <- (ADD2S 54625962027).
  rewrite (Nat.div_mod_eq 54625962029 1048576) at 1.
  rewrite D77sscX, M77sscX.
  rewrite (Nat.div_mod_eq 54625962027 1048576).
  rewrite D77sscY, M77sscY.
  rewrite <- Nat.add_assoc.
  rewrite (E77ssc).
  reflexivity.
Qed.
Lemma REP77c : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 54625962027 ++ w
  = (1, 1) :: repeat (1, 2) 54625962029 ++ w.
Proof. intro w. rewrite NUM77ssc. reflexivity. Qed.
Lemma NUM77tc1 : 7334756709 = S (S (S 7334756706)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM77tc2 : 4984960966 = S 4984960965.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM77tc3 : 7334756707 = S 7334756706.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
