Require Import List Arith Lia.
Require Import Grind34h.

(* Factored list identities for the PX2A steps of           *)
(* CASCADE66 whose produced (1, 2)s merge into a spine      *)
(* repeat of length > 175000 (auto-detected by gen65.py).   *)
Lemma E66ssaX : 4879104352 = 1048576 * 4653 + 80224.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT66ssaX : 80224 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D66ssaX : 4879104352 / 1048576 = 4653.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66ssaX E66ssaX). Qed.
Lemma M66ssaX : 4879104352 mod 1048576 = 80224.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66ssaX E66ssaX). Qed.
Lemma E66ssaY : 4879104350 = 1048576 * 4653 + 80222.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT66ssaY : 80222 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D66ssaY : 4879104350 / 1048576 = 4653.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66ssaY E66ssaY). Qed.
Lemma M66ssaY : 4879104350 mod 1048576 = 80222.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66ssaY E66ssaY). Qed.
Lemma E66ssa : 80222 + 2 = 80224.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM66ssa : 4879104352 = S (S 4879104350).
Proof.
  rewrite <- (ADD2S 4879104350).
  rewrite (Nat.div_mod_eq 4879104352 1048576) at 1.
  rewrite D66ssaX, M66ssaX.
  rewrite (Nat.div_mod_eq 4879104350 1048576).
  rewrite D66ssaY, M66ssaY.
  rewrite <- Nat.add_assoc.
  rewrite (E66ssa).
  reflexivity.
Qed.
Lemma REP66a : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4879104350 ++ w
  = (1, 1) :: repeat (1, 2) 4879104352 ++ w.
Proof. intro w. rewrite NUM66ssa. reflexivity. Qed.
Lemma NUM66ta1 : 3482565561 = S (S (S 3482565558)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66ta2 : 739869489 = S 739869488.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66ta3 : 3482565559 = S 3482565558.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E66ssbX : 739869489 = 1048576 * 705 + 623409.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT66ssbX : 623409 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D66ssbX : 739869489 / 1048576 = 705.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66ssbX E66ssbX). Qed.
Lemma M66ssbX : 739869489 mod 1048576 = 623409.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66ssbX E66ssbX). Qed.
Lemma E66ssbY : 739869487 = 1048576 * 705 + 623407.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT66ssbY : 623407 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D66ssbY : 739869487 / 1048576 = 705.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66ssbY E66ssbY). Qed.
Lemma M66ssbY : 739869487 mod 1048576 = 623407.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66ssbY E66ssbY). Qed.
Lemma E66ssb : 623407 + 2 = 623409.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM66ssb : 739869489 = S (S 739869487).
Proof.
  rewrite <- (ADD2S 739869487).
  rewrite (Nat.div_mod_eq 739869489 1048576) at 1.
  rewrite D66ssbX, M66ssbX.
  rewrite (Nat.div_mod_eq 739869487 1048576).
  rewrite D66ssbY, M66ssbY.
  rewrite <- Nat.add_assoc.
  rewrite (E66ssb).
  reflexivity.
Qed.
Lemma REP66b : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 739869487 ++ w
  = (1, 1) :: repeat (1, 2) 739869489 ++ w.
Proof. intro w. rewrite NUM66ssb. reflexivity. Qed.
Lemma NUM66tb1 : 373205295 = S (S (S 373205292)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66tb2 : 9823275 = S 9823274.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66tb3 : 373205293 = S 373205292.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66ssc : 9823275 = S (S 9823273).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP66c : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 9823273 ++ w
  = (1, 1) :: repeat (1, 2) 9823275 ++ w.
Proof. intro w. rewrite NUM66ssc. reflexivity. Qed.
Lemma NUM66tc1 : 5805225 = S (S (S 5805222)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66tc2 : 994087 = S 994086.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66tc3 : 5805223 = S 5805222.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66ssd : 994087 = S (S 994085).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP66d : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 994085 ++ w
  = (1, 1) :: repeat (1, 2) 994087 ++ w.
Proof. intro w. rewrite NUM66ssd. reflexivity. Qed.
Lemma NUM66td1 : 525874 = S (S (S 525871)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66td2 : 62734 = S 62733.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66td3 : 525872 = S 525871.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66sse : 23463602 = S (S 23463600).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP66e : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 23463600 ++ w
  = (1, 1) :: repeat (1, 2) 23463602 ++ w.
Proof. intro w. rewrite NUM66sse. reflexivity. Qed.
Lemma NUM66te1 : 11811453 = S (S (S 11811450)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66te2 : 1117264 = S 1117263.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66te3 : 11811451 = S 11811450.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66ssf : 1117264 = S (S 1117262).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP66f : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1117262 ++ w
  = (1, 1) :: repeat (1, 2) 1117264 ++ w.
Proof. intro w. rewrite NUM66ssf. reflexivity. Qed.
Lemma NUM66tf1 : 277227 = S (S (S 277224)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66tf2 : 173893 = S 173892.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66tf3 : 277225 = S 277224.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66ssg : 2511758 = S (S 2511756).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP66g : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2511756 ++ w
  = (1, 1) :: repeat (1, 2) 2511758 ++ w.
Proof. intro w. rewrite NUM66ssg. reflexivity. Qed.
Lemma NUM66tg1 : 1291157 = S (S (S 1291154)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66tg2 : 17999 = S 17998.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66tg3 : 1291155 = S 1291154.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66ssh : 187280 = S (S 187278).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP66h : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 187278 ++ w
  = (1, 1) :: repeat (1, 2) 187280 ++ w.
Proof. intro w. rewrite NUM66ssh. reflexivity. Qed.
Lemma NUM66th1 : 107023 = S (S (S 107020)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66th2 : 34471 = S 34470.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66th3 : 107021 = S 107020.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E66ssiX : 51480612 = 1048576 * 49 + 100388.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT66ssiX : 100388 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D66ssiX : 51480612 / 1048576 = 49.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66ssiX E66ssiX). Qed.
Lemma M66ssiX : 51480612 mod 1048576 = 100388.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66ssiX E66ssiX). Qed.
Lemma E66ssiY : 51480610 = 1048576 * 49 + 100386.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT66ssiY : 100386 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D66ssiY : 51480610 / 1048576 = 49.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66ssiY E66ssiY). Qed.
Lemma M66ssiY : 51480610 mod 1048576 = 100386.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66ssiY E66ssiY). Qed.
Lemma E66ssi : 100386 + 2 = 100388.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM66ssi : 51480612 = S (S 51480610).
Proof.
  rewrite <- (ADD2S 51480610).
  rewrite (Nat.div_mod_eq 51480612 1048576) at 1.
  rewrite D66ssiX, M66ssiX.
  rewrite (Nat.div_mod_eq 51480610 1048576).
  rewrite D66ssiY, M66ssiY.
  rewrite <- Nat.add_assoc.
  rewrite (E66ssi).
  reflexivity.
Qed.
Lemma REP66i : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 51480610 ++ w
  = (1, 1) :: repeat (1, 2) 51480612 ++ w.
Proof. intro w. rewrite NUM66ssi. reflexivity. Qed.
Lemma NUM66ti1 : 29091184 = S (S (S 29091181)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66ti2 : 2924400 = S 2924399.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66ti3 : 29091182 = S 29091181.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66ssj : 2924400 = S (S 2924398).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP66j : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2924398 ++ w
  = (1, 1) :: repeat (1, 2) 2924400 ++ w.
Proof. intro w. rewrite NUM66ssj. reflexivity. Qed.
Lemma NUM66tj1 : 256226 = S (S (S 256223)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66tj2 : 44426 = S 44425.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66tj3 : 256224 = S 256223.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66ssk : 5848804 = S (S 5848802).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP66k : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 5848802 ++ w
  = (1, 1) :: repeat (1, 2) 5848804 ++ w.
Proof. intro w. rewrite NUM66ssk. reflexivity. Qed.
Lemma NUM66tk1 : 3091771 = S (S (S 3091768)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66tk2 : 94549 = S 94548.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66tk3 : 3091769 = S 3091768.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66ssl : 189102 = S (S 189100).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP66l : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 189100 ++ w
  = (1, 1) :: repeat (1, 2) 189102 ++ w.
Proof. intro w. rewrite NUM66ssl. reflexivity. Qed.
Lemma NUM66tl1 : 115064 = S (S (S 115061)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66tl2 : 13679 = S 13678.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66tl3 : 115062 = S 115061.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66ssm : 378208 = S (S 378206).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP66m : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 378206 ++ w
  = (1, 1) :: repeat (1, 2) 378208 ++ w.
Proof. intro w. rewrite NUM66ssm. reflexivity. Qed.
Lemma NUM66tm1 : 210279 = S (S (S 210276)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66tm2 : 68691 = S 68690.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66tm3 : 210277 = S 210276.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66ssn : 829314 = S (S 829312).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP66n : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 829312 ++ w
  = (1, 1) :: repeat (1, 2) 829314 ++ w.
Proof. intro w. rewrite NUM66ssn. reflexivity. Qed.
Lemma NUM66tn1 : 515594 = S (S (S 515591)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66tn2 : 71682 = S 71681.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM66tn3 : 515592 = S 515591.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
