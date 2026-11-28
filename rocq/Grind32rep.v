Require Import List Arith Lia.
Require Import Grind32h.

(* Factored list identities for the PX2A steps of           *)
(* CASCADE64 whose produced (1, 2)s merge into a spine      *)
(* repeat of length > 175000 (auto-detected by gen64.py).   *)
Lemma E64ssaX : 1191297120 = 1048576 * 1136 + 114784.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT64ssaX : 114784 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D64ssaX : 1191297120 / 1048576 = 1136.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT64ssaX E64ssaX). Qed.
Lemma M64ssaX : 1191297120 mod 1048576 = 114784.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT64ssaX E64ssaX). Qed.
Lemma E64ssaY : 1191297118 = 1048576 * 1136 + 114782.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT64ssaY : 114782 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D64ssaY : 1191297118 / 1048576 = 1136.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT64ssaY E64ssaY). Qed.
Lemma M64ssaY : 1191297118 mod 1048576 = 114782.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT64ssaY E64ssaY). Qed.
Lemma E64ssa : 114782 + 2 = 114784.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM64ssa : 1191297120 = S (S 1191297118).
Proof.
  rewrite <- (ADD2S 1191297118).
  rewrite (Nat.div_mod_eq 1191297120 1048576) at 1.
  rewrite D64ssaX, M64ssaX.
  rewrite (Nat.div_mod_eq 1191297118 1048576).
  rewrite D64ssaY, M64ssaY.
  rewrite <- Nat.add_assoc.
  rewrite (E64ssa).
  reflexivity.
Qed.
Lemma REP64a : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1191297118 ++ w
  = (1, 1) :: repeat (1, 2) 1191297120 ++ w.
Proof. intro w. rewrite NUM64ssa. reflexivity. Qed.
Lemma NUM64ta1 : 842094153 = S (S (S 842094150)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64ta2 : 130856035 = S 130856034.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64ta3 : 842094151 = S 842094150.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E64ssbX : 130856035 = 1048576 * 124 + 832611.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT64ssbX : 832611 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D64ssbX : 130856035 / 1048576 = 124.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT64ssbX E64ssbX). Qed.
Lemma M64ssbX : 130856035 mod 1048576 = 832611.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT64ssbX E64ssbX). Qed.
Lemma E64ssbY : 130856033 = 1048576 * 124 + 832609.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT64ssbY : 832609 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D64ssbY : 130856033 / 1048576 = 124.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT64ssbY E64ssbY). Qed.
Lemma M64ssbY : 130856033 mod 1048576 = 832609.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT64ssbY E64ssbY). Qed.
Lemma E64ssb : 832609 + 2 = 832611.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM64ssb : 130856035 = S (S 130856033).
Proof.
  rewrite <- (ADD2S 130856033).
  rewrite (Nat.div_mod_eq 130856035 1048576) at 1.
  rewrite D64ssbX, M64ssbX.
  rewrite (Nat.div_mod_eq 130856033 1048576).
  rewrite D64ssbY, M64ssbY.
  rewrite <- Nat.add_assoc.
  rewrite (E64ssb).
  reflexivity.
Qed.
Lemma REP64b : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 130856033 ++ w
  = (1, 1) :: repeat (1, 2) 130856035 ++ w.
Proof. intro w. rewrite NUM64ssb. reflexivity. Qed.
Lemma NUM64tb1 : 65515088 = S (S (S 65515085)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tb2 : 349423 = S 349422.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tb3 : 65515086 = S 65515085.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64ssc : 349423 = S (S 349421).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP64c : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 349421 ++ w
  = (1, 1) :: repeat (1, 2) 349423 ++ w.
Proof. intro w. rewrite NUM64ssc. reflexivity. Qed.
Lemma NUM64tc1 : 101323 = S (S (S 101320)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tc2 : 57668 = S 57667.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tc3 : 101321 = S 101320.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64ssd : 800172 = S (S 800170).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP64d : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 800170 ++ w
  = (1, 1) :: repeat (1, 2) 800172 ++ w.
Proof. intro w. rewrite NUM64ssd. reflexivity. Qed.
Lemma NUM64td1 : 407091 = S (S (S 407088)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64td2 : 5526 = S 5525.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64td3 : 407089 = S 407088.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64sse : 1646452 = S (S 1646450).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP64e : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1646450 ++ w
  = (1, 1) :: repeat (1, 2) 1646452 ++ w.
Proof. intro w. rewrite NUM64sse. reflexivity. Qed.
Lemma NUM64te1 : 992896 = S (S (S 992893)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64te2 : 139039 = S 139038.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64te3 : 992894 = S 992893.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64ssf : 301654 = S (S 301652).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP64f : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 301652 ++ w
  = (1, 1) :: repeat (1, 2) 301654 ++ w.
Proof. intro w. rewrite NUM64ssf. reflexivity. Qed.
Lemma NUM64tf1 : 150967 = S (S (S 150964)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tf2 : 163 = S 162.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tf3 : 150965 = S 150964.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64ssg : 3292908 = S (S 3292906).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP64g : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3292906 ++ w
  = (1, 1) :: repeat (1, 2) 3292908 ++ w.
Proof. intro w. rewrite NUM64ssg. reflexivity. Qed.
Lemma NUM64tg1 : 1757957 = S (S (S 1757954)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tg2 : 681077 = S 681076.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tg3 : 1757955 = S 1757954.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64ssh : 681077 = S (S 681075).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP64h : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 681075 ++ w
  = (1, 1) :: repeat (1, 2) 681077 ++ w.
Proof. intro w. rewrite NUM64ssh. reflexivity. Qed.
Lemma NUM64th1 : 342150 = S (S (S 342147)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64th2 : 22351 = S 22350.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64th3 : 342148 = S 342147.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64ssi : 6981620 = S (S 6981618).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP64i : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 6981618 ++ w
  = (1, 1) :: repeat (1, 2) 6981620 ++ w.
Proof. intro w. rewrite NUM64ssi. reflexivity. Qed.
Lemma NUM64ti1 : 4655066 = S (S (S 4655063)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64ti2 : 876556 = S 876555.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64ti3 : 4655064 = S 4655063.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64ssj : 876556 = S (S 876554).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP64j : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 876554 ++ w
  = (1, 1) :: repeat (1, 2) 876556 ++ w.
Proof. intro w. rewrite NUM64ssj. reflexivity. Qed.
Lemma NUM64tj1 : 111515 = S (S (S 111512)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tj2 : 59938 = S 59937.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tj3 : 111513 = S 111512.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64ssk : 13963244 = S (S 13963242).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP64k : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 13963242 ++ w
  = (1, 1) :: repeat (1, 2) 13963244 ++ w.
Proof. intro w. rewrite NUM64ssk. reflexivity. Qed.
Lemma NUM64tk1 : 9883571 = S (S (S 9883568)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tk2 : 1864629 = S 1864628.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tk3 : 9883569 = S 9883568.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64ssl : 1864629 = S (S 1864627).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP64l : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1864627 ++ w
  = (1, 1) :: repeat (1, 2) 1864629 ++ w.
Proof. intro w. rewrite NUM64ssl. reflexivity. Qed.
Lemma NUM64tl1 : 936494 = S (S (S 936491)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tl2 : 6607 = S 6606.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tl3 : 936492 = S 936491.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E64ssmX : 261712074 = 1048576 * 249 + 616650.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT64ssmX : 616650 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D64ssmX : 261712074 / 1048576 = 249.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT64ssmX E64ssmX). Qed.
Lemma M64ssmX : 261712074 mod 1048576 = 616650.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT64ssmX E64ssmX). Qed.
Lemma E64ssmY : 261712072 = 1048576 * 249 + 616648.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT64ssmY : 616648 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D64ssmY : 261712072 / 1048576 = 249.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT64ssmY E64ssmY). Qed.
Lemma M64ssmY : 261712072 mod 1048576 = 616648.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT64ssmY E64ssmY). Qed.
Lemma E64ssm : 616648 + 2 = 616650.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM64ssm : 261712074 = S (S 261712072).
Proof.
  rewrite <- (ADD2S 261712072).
  rewrite (Nat.div_mod_eq 261712074 1048576) at 1.
  rewrite D64ssmX, M64ssmX.
  rewrite (Nat.div_mod_eq 261712072 1048576).
  rewrite D64ssmY, M64ssmY.
  rewrite <- Nat.add_assoc.
  rewrite (E64ssm).
  reflexivity.
Qed.
Lemma REP64m : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 261712072 ++ w
  = (1, 1) :: repeat (1, 2) 261712074 ++ w.
Proof. intro w. rewrite NUM64ssm. reflexivity. Qed.
Lemma NUM64tm1 : 142303472 = S (S (S 142303469)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tm2 : 34080801 = S 34080800.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tm3 : 142303470 = S 142303469.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64ssn : 34080801 = S (S 34080799).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP64n : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 34080799 ++ w
  = (1, 1) :: repeat (1, 2) 34080801 ++ w.
Proof. intro w. rewrite NUM64ssn. reflexivity. Qed.
Lemma NUM64tn1 : 17692506 = S (S (S 17692503)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tn2 : 2299338 = S 2299337.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tn3 : 17692504 = S 17692503.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64sso : 2299338 = S (S 2299336).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP64o : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2299336 ++ w
  = (1, 1) :: repeat (1, 2) 2299338 ++ w.
Proof. intro w. rewrite NUM64sso. reflexivity. Qed.
Lemma NUM64to1 : 312957 = S (S (S 312954)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64to2 : 168026 = S 168025.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64to3 : 312955 = S 312954.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64ssp : 4911636 = S (S 4911634).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP64p : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4911634 ++ w
  = (1, 1) :: repeat (1, 2) 4911636 ++ w.
Proof. intro w. rewrite NUM64ssp. reflexivity. Qed.
Lemma NUM64tp1 : 2467364 = S (S (S 2467361)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tp2 : 19450 = S 19449.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tp3 : 2467362 = S 2467361.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64ssq : 211314 = S (S 211312).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP64q : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 211312 ++ w
  = (1, 1) :: repeat (1, 2) 211314 ++ w.
Proof. intro w. rewrite NUM64ssq. reflexivity. Qed.
Lemma NUM64tq1 : 110594 = S (S (S 110591)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tq2 : 11633 = S 11632.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tq3 : 110592 = S 110591.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64ssr : 422632 = S (S 422630).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP64r : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 422630 ++ w
  = (1, 1) :: repeat (1, 2) 422632 ++ w.
Proof. intro w. rewrite NUM64ssr. reflexivity. Qed.
Lemma NUM64tr1 : 252061 = S (S (S 252058)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tr2 : 51619 = S 51618.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM64tr3 : 252059 = S 252058.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
